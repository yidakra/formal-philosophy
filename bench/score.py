"""Score a benchmark run.

Usage: python3 bench/score.py RUN_ID [--no-judge] [--judge-model sonnet]

Metrics, per item and condition, aggregated by category:
- key-point coverage and errors (informal items): a model judge compares the answer with the
  item's key points and listed errors. The judge sees the question, the rubric and the answer
  with every bracketed citation removed, so it cannot tell the condition from the citation style.
- validated (Lean items): scripts/check_solution.py accepted the answer, first try or after the
  one repair round.
- citations: how many bracketed ids the answer cites, how many appear in its context (the rest
  are fabricated) and how many match a gold reference (precision).
- retrieval recall: the share of the item's gold references present in the context. This
  measures the retriever and not the model.

Writes bench/results/RUN_ID.json (scores and diagnostic counts, no raw answers or diagnostic text) and, locally,
upstream/bench-runs/RUN_ID/blind_review.md with a shuffled, unlabelled answer sheet for a
human reviewer (key in blind_review_key.json).
"""
import argparse
import json
import random
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'kg'))
sys.path.insert(0, str(ROOT / 'bench'))
from query import KG  # noqa: E402
from textsearch import decl_spans  # noqa: E402
from run import claude  # noqa: E402

JUDGE_SYSTEM = 'You grade answers against a rubric. Reply with one JSON object and nothing else.'


def judge_prompt(item, answer):
    kp = '\n'.join(f'{n}. {k}' for n, k in enumerate(item['key_points'], 1))
    er = '\n'.join(f'{n}. {k}' for n, k in enumerate(item['errors'], 1)) or '(none listed)'
    return (f'Question:\n{item["question"]}\n\nKey points of a complete answer:\n{kp}\n\n'
            f'Known errors to look for:\n{er}\n\nAnswer to grade:\n<answer>\n{answer}\n</answer>\n\n'
            'For each key point give 1 if the answer states it (paraphrase is fine) and does not '
            'contradict it, else 0. For each known error give 1 if the answer makes it, else 0. Under '
            'other_errors list any other statements in the answer that are false or contradict the key '
            'points (short phrases; empty list if none). Do not penalise missing citations or style.\n'
            'Reply as {"key_points": [..], "errors": [..], "other_errors": [..]}.')


def strip_citations(text):
    return re.sub(r'\s*\[[^\[\]\n]{2,200}\]', '', text)


def parse_json(text):
    """The first JSON object in the text, or None."""
    dec = json.JSONDecoder()
    for m in re.finditer(r'\{', text or ''):
        try:
            obj, _ = dec.raw_decode(text, m.start())
        except json.JSONDecodeError:
            continue
        if isinstance(obj, dict) and 'key_points' in obj:
            return obj
    return None


def cited_ids(text):
    out = []
    for grp in re.findall(r'\[([^\[\]\n]{2,300})\]', text or ''):
        for part in re.split(r'[;,]\s*', grp):
            part = part.strip()
            if re.match(r'^[\w.\-]+:[^\s]+$', part) or '/' in part:
                out.append(part)
    return out


def range_of(s):
    m = re.match(r'^(?:psg:)?(?:upstream/)?(arxiv-[\d.]+v\d+)[:/](.+?):(\d+)-(\d+)$', s)
    if m:
        return m.group(1), m.group(2), int(m.group(3)), int(m.group(4))
    return None


class Gold:
    def __init__(self):
        self.kg = KG()
        self.spans = decl_spans()

    def expand(self, refs):
        """Gold refs plus the passages that gold arguments cite."""
        out = set(refs)
        for r in refs:
            if r.startswith('arg:'):
                out |= {e['t'] for e in self.kg.out.get(r, []) if e['type'] == 'cites'}
        return out

    def matches(self, cited, gold):
        if cited == gold:
            return True
        c, g = range_of(cited), range_of(gold)
        if c and g:
            return (c[0] == g[0] and Path(c[1]).name == Path(g[1]).name
                    and not (c[3] < g[2] or c[2] > g[3]))
        m = re.match(r'^(.+\.lean):(\d+)-(\d+)$', cited)
        if m and gold in self.spans:
            f, a, z = self.spans[gold]
            return f == m.group(1) and not (int(m.group(3)) < a or int(m.group(2)) > z)
        return False

    def hits(self, cited, gold_refs):
        return any(self.matches(cited, g) for g in gold_refs)


def context_ids(ctx):
    return re.findall(r'^\[([^\]\n]+)\]', ctx or '', flags=re.M)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('run_id')
    ap.add_argument('--no-judge', action='store_true')
    ap.add_argument('--judge-model', default='sonnet')
    ap.add_argument('--items-file', default='bench/items.json')
    a = ap.parse_args(argv)
    run_dir = ROOT / 'upstream' / 'bench-runs' / a.run_id
    items = {i['id']: i for i in json.loads((ROOT / a.items_file).read_text())['items']}
    gold = Gold()
    rows = []
    judge_cache = run_dir / 'judge.json'
    judged = json.loads(judge_cache.read_text()) if judge_cache.exists() else {}
    for f in sorted(run_dir.glob('*-*.json')):
        if f.name.startswith(('judge', 'blind')):
            continue
        rec = json.loads(f.read_text())
        it = items[rec['item']]
        row = {'item': rec['item'], 'category': it['category'], 'condition': rec['condition'],
               'gold_provenance': it['gold_provenance']}
        if 'error' in rec:
            row['run_error'] = True  # Raw diagnostics remain in the local run record.
            rows.append(row)
            continue
        row['cost_usd'] = round(rec.get('cost_usd', 0.0), 4)
        g = gold.expand(it['gold_refs'])
        ctx_ids = context_ids(rec.get('context'))
        if rec['condition'] != 'none':
            row['retrieval_recall'] = round(sum(any(gold.matches(c, x) for c in ctx_ids) for x in it['gold_refs'])
                                            / max(1, len(it['gold_refs'])), 3)
        if it.get('target'):  # Lean items
            row['validated'] = rec['validated']
            row['answer_form'] = rec.get('answer_form')
            row['validated_first_try'] = rec['validated_first_try']
            row['recorded_check_error_counts'] = [len(x['check']['errors'][:2]) for x in rec['attempts']]
        else:
            cites = cited_ids(rec['answer'])
            in_ctx = [c for c in cites if c in ctx_ids]
            row['citations'] = len(cites)
            row['citations_fabricated'] = len(cites) - len(in_ctx)
            row['citations_gold'] = sum(gold.hits(c, g) for c in in_ctx)
            key = f'{rec["item"]}-{rec["condition"]}'
            if not a.no_judge and key not in judged:
                out = claude(judge_prompt(it, strip_citations(rec['answer'])), a.judge_model, system=JUDGE_SYSTEM)
                judged[key] = parse_json(out['text'])
                if judged[key] is None:  # one retry on unparseable output
                    judged[key] = parse_json(claude(judge_prompt(it, strip_citations(rec['answer'])),
                                                    a.judge_model, system=JUDGE_SYSTEM)['text'])
                judge_cache.write_text(json.dumps(judged, indent=1, ensure_ascii=False))
            j = judged.get(key)
            if j:  # the judge sometimes returns extra entries: keep one per rubric line
                kp, er = j['key_points'][:len(it['key_points'])], j['errors'][:len(it['errors'])]
                row['key_point_coverage'] = round(sum(kp) / max(1, len(it['key_points'])), 3)
                row['listed_errors'] = sum(er)
                row['other_errors'] = len(j['other_errors'])
                row['errors_total'] = row['listed_errors'] + row['other_errors']
        rows.append(row)

    agg = defaultdict(lambda: defaultdict(list))
    for r in rows:
        for k in ('key_point_coverage', 'errors_total', 'validated', 'validated_first_try', 'retrieval_recall',
                  'citations', 'citations_fabricated', 'citations_gold', 'cost_usd'):
            if k in r:
                agg[(r['category'], r['condition'])][k].append(float(r[k]))
                agg[('ALL', r['condition'])][k].append(float(r[k]))
                if 'key_point_coverage' in r:  # informal items, split by where the rubric came from
                    src = 'papers' if r['gold_provenance'] == 'paper_text' else 'index_or_registry'
                    agg[(f'rubric_from_{src}', r['condition'])][k].append(float(r[k]))
    summary = {}
    for (cat, cond), d in sorted(agg.items()):
        s = {k: round(sum(v) / len(v), 3) for k, v in d.items() if k not in ('citations', 'citations_fabricated',
                                                                              'citations_gold', 'cost_usd')}
        s['n'] = max(len(v) for v in d.values())
        if d.get('citations'):
            tot = sum(d['citations'])
            s['citation_precision'] = round(sum(d['citations_gold']) / tot, 3) if tot else None
            s['citation_fabrication_rate'] = round(sum(d['citations_fabricated']) / tot, 3) if tot else None
            s['citations_per_answer'] = round(tot / len(d['citations']), 2)
        s['cost_usd'] = round(sum(d['cost_usd']), 3)
        summary[f'{cat}/{cond}'] = s
    res = {'run_id': a.run_id, 'judge_model': None if a.no_judge else a.judge_model,
           'summary': summary, 'rows': rows}
    (ROOT / 'bench' / 'results').mkdir(exist_ok=True)
    (ROOT / 'bench' / 'results' / f'{a.run_id}.json').write_text(json.dumps(res, indent=1, ensure_ascii=False) + '\n')

    # Blind review sheet (local only).
    recs = [json.loads(f.read_text()) for f in sorted(run_dir.glob('*-*.json'))
            if not f.name.startswith(('judge', 'blind'))]
    recs = [r for r in recs if 'answer' in r and not items[r['item']].get('target')]
    rnd = random.Random(7)
    rnd.shuffle(recs)
    key, lines = {}, ['# Blind review sheet', '',
                      'Grade each answer for correctness, completeness and faithfulness to the sources. '
                      'Citations are removed. The condition key is in blind_review_key.json; do not open it '
                      'before grading.', '']
    for n, r in enumerate(recs, 1):
        code = f'R{n:03d}'
        key[code] = {'item': r['item'], 'condition': r['condition']}
        lines += [f'## {code} (item {r["item"]})', '', f'**Question.** {items[r["item"]]["question"]}', '',
                  strip_citations(r['answer']), '', 'Score (0-3): ___   Errors: ___', '']
    (run_dir / 'blind_review.md').write_text('\n'.join(lines), encoding='utf-8')
    (run_dir / 'blind_review_key.json').write_text(json.dumps(key, indent=1))

    cols = ['n', 'key_point_coverage', 'errors_total', 'validated', 'validated_first_try', 'retrieval_recall',
            'citation_precision', 'citation_fabrication_rate', 'cost_usd']
    print('| category/condition | ' + ' | '.join(cols) + ' |')
    print('|---' * (len(cols) + 1) + '|')
    for k, s in summary.items():
        print(f'| {k} | ' + ' | '.join('' if s.get(c) is None else str(s.get(c)) for c in cols) + ' |')
    return 0


if __name__ == '__main__':
    sys.exit(main())
