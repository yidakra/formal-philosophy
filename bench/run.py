"""Run the retrieval benchmark: no retrieval vs text retrieval vs graph-assisted retrieval.

Usage: python3 bench/run.py [--items A1 C1 ...] [--conditions none text graph graph2] [--run-id ID]
                            [--items-file bench/items.json] [--model sonnet] [--budget 8000] [--workers 4]

For every item and condition the same model gets the same prompt, except for the context
block: empty (none), BM25 chunks (kg/textsearch.py; `text_raw` over the papers and upstream
Lean only, `text` also over our Lean, registry and curated records) or graph context (kg/query.py: `graph` is
the run1 retriever, `graph2` the breadth-first one revised after run1, `graph3` graph2 with every
paper paragraph added as a passage node), all cut to the same
character budget and with the item's held-out nodes hidden from each.

bench/necessity.json holds the open necessity targets instead of benchmark items; the same
runner attempts them.

The solver is the `claude` CLI with every tool disabled, no MCP servers, no settings and no
session persistence, run in an empty directory: it sees only the prompt.

Lean items: the answer is checked by scripts/check_solution.py (pinned statement, standard
axioms, held-out witnesses banned). A rejected answer gets one repair round with the checker's
messages, the same for every condition.

Raw answers go to upstream/bench-runs/<run-id>/ (local only: answers may quote the
license-unclear sources). Score them with bench/score.py.
"""
import argparse
import json
import re
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'kg'))
sys.path.insert(0, str(ROOT / 'scripts'))
from query import KG, Holdout  # noqa: E402
from textsearch import TextIndex  # noqa: E402
import check_solution  # noqa: E402

SYSTEM = ('You are a careful research assistant in formal philosophy: higher-order modal logic and '
          "Gödel's ontological argument and its variants. Be precise and concise. Do not guess silently: "
          'if you are unsure, say so.')

TEXT_INSTR = ('Answer in at most 250 words. When you rely on a context item, cite its bracketed id exactly '
              'as given, e.g. [id]. Cite only items that appear in the context.')
NONE_INSTR = 'Answer in at most 250 words. No context is provided; answer from your own knowledge and do not cite.'


def lean_spans(names):
    """Source of our own declarations, with their doc comments."""
    data = json.loads((ROOT / 'index' / 'pilot.json').read_text(encoding='utf-8'))
    pos = {d['name']: (m['module'], d['pos']) for m in data['modules'] for d in m['declarations'] if d.get('pos')}
    out = []
    for n in names:
        mod, p = pos[n]
        lines = (ROOT / (mod.replace('.', '/') + '.lean')).read_text(encoding='utf-8').splitlines()
        a = p['line'] - 1
        if a > 0 and lines[a - 1].rstrip().endswith('-/'):
            while a > 0 and not lines[a - 1].lstrip().startswith('/--'):
                a -= 1
            a -= 1
        out.append(f'-- {n} ({mod})\n' + '\n'.join(lines[a:p['end_line']]))
    return '\n\n'.join(out)


FORM = {'solution': 'theorem solution : {stmt} := ...', 'disproof': 'theorem disproof : ¬ {stmt} := ...'}


def lean_prompt(item, target, context, condition):
    stmt_file = ROOT / (target['lean_module'].replace('.', '/') + '.lean')
    homl = (ROOT / 'PhilosophyPilot' / 'HOML.lean').read_text(encoding='utf-8')
    parts = [
        f'Task: {item["question"]}',
        f'The frozen statement (file {stmt_file.relative_to(ROOT)}):\n```lean\n{stmt_file.read_text(encoding="utf-8")}```',
        f'The embedding (PhilosophyPilot/HOML.lean):\n```lean\n{homl}```',
        f'The definitions the statement uses:\n```lean\n{lean_spans(item["context_decls"])}\n```',
        'Write Lean 4 (version 4.33, core library only, no Mathlib). Your code is inserted after '
        '`import PhilosophyPilot` and `import Targets`, inside `namespace Solution`. Give any helper '
        'definitions or lemmas first, then exactly one of\n'
        + ''.join(f'  {FORM[a].format(stmt=target["statement"])}\n' for a in target['accepts']) +
        'Forbidden anywhere in your code: sorry, admit, axiom, native_decide, set_option, import, macro, '
        'notation, any # command and any double quote character. Use fully qualified names or '
        '`open PhilosophyPilot.HOML in` before a declaration.'
        + (' Some existing declarations are held out and rejected by the checker: you cannot reuse an '
           'existing refutation of this exact statement.' if target.get('banned_constants') else ''),
    ]
    if condition != 'none':
        parts.append('Retrieved context from the research corpus (each item starts with a bracketed id):\n'
                     f'<context>\n{context}\n</context>')
    parts.append('Reply with a single ```lean code block and nothing else.')
    return '\n\n'.join(parts)


def text_prompt(item, context, condition):
    parts = [f'Question: {item["question"]}']
    if condition != 'none':
        parts.append('Retrieved context from the research corpus (each item starts with a bracketed id):\n'
                     f'<context>\n{context}\n</context>')
        parts.append(TEXT_INSTR)
    else:
        parts.append(NONE_INSTR)
    return '\n\n'.join(parts)


def claude(prompt, model, system=SYSTEM, timeout=900):
    cmd = ['claude', '-p', '--model', model, '--tools', '', '--strict-mcp-config', '--mcp-config',
           '{"mcpServers":{}}', '--no-session-persistence', '--setting-sources', '', '--output-format',
           'json', '--system-prompt', system]
    err = ''
    with tempfile.TemporaryDirectory() as d:
        for attempt in range(3):
            proc = subprocess.run(cmd, input=prompt, capture_output=True, text=True, cwd=d, timeout=timeout)
            try:
                out = json.loads(proc.stdout)
            except json.JSONDecodeError:
                out = None
            if out and not out.get('is_error'):
                return {'text': out.get('result', ''), 'cost_usd': out.get('total_cost_usd', 0.0),
                        'models': sorted((out.get('modelUsage') or {}).keys())}
            err = proc.stderr[-500:] or proc.stdout[-500:]
            time.sleep(10 * (attempt + 1))
    raise RuntimeError(f'claude failed: {err}')


def lean_code(text):
    m = re.findall(r'```lean\s*\n(.*?)```', text, flags=re.S)
    return (m[-1] if m else text).strip()


# graph: the run1 retriever; graph2: revised after run1 (kg/query.py, strategy 'bfs');
# graph3: graph2 over the graph with every paper paragraph added (KG(paragraphs=True)), frozen
# before the held-out items were run.
STRATEGY = {'graph': 'dfs', 'graph2': 'bfs', 'graph3': 'bfs'}


def retrieval_query(item, target=None):
    q = item['question']
    if target:
        q += ' ' + target['statement'] + ' ' + ' '.join(item['context_decls']) + ' countermodel witness frame'
    return q


def run_one(item, condition, kg, txt, targets, model, budget):
    target = targets.get(item.get('target'))
    hold = Holdout(item.get('holdout_nodes', []))
    q = retrieval_query(item, target)
    if condition == 'none':
        context = ''
    elif condition in ('text', 'text_raw'):
        context = txt[condition].context(q, budget, hold)
    else:
        context = kg[condition].context(q, budget, hold, strategy=STRATEGY[condition])
    rec = {'item': item['id'], 'condition': condition, 'model': model, 'budget': budget,
           'context_chars': len(context), 'context': context}
    if target:  # Lean item: the answer goes through scripts/check_solution.py
        prompt = lean_prompt(item, target, context, condition)
        ans = claude(prompt, model)
        code = lean_code(ans['text'])
        chk = check_solution.check(target['id'], code)
        rec['attempts'] = [{'answer': ans['text'], 'check': chk, 'cost_usd': ans['cost_usd'], 'models': ans['models']}]
        if not chk['ok']:
            repair = (prompt + '\n\nYour previous answer:\n```lean\n' + code + '\n```\n\nThe checker rejected it:\n'
                      + '\n'.join(chk['errors'])[:3000] + '\n\nReply with a corrected single ```lean code block.')
            ans2 = claude(repair, model)
            chk2 = check_solution.check(target['id'], lean_code(ans2['text']))
            rec['attempts'].append({'answer': ans2['text'], 'check': chk2, 'cost_usd': ans2['cost_usd'],
                                    'models': ans2['models']})
        rec['validated'] = any(x['check']['ok'] for x in rec['attempts'])
        rec['validated_first_try'] = rec['attempts'][0]['check']['ok']
        rec['cost_usd'] = sum(x['cost_usd'] for x in rec['attempts'])
        rec['answer'] = rec['attempts'][-1]['answer']
        ok = [x['check'] for x in rec['attempts'] if x['check']['ok']]
        rec['answer_form'] = ok[0].get('form') if ok else None
    else:
        ans = claude(text_prompt(item, context, condition), model)
        rec.update(answer=ans['text'], cost_usd=ans['cost_usd'], models=ans['models'])
    return rec


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--items', nargs='*')
    ap.add_argument('--items-file', default='bench/items.json')
    ap.add_argument('--conditions', nargs='*', default=['none', 'text', 'graph'])
    ap.add_argument('--run-id', default=time.strftime('%Y%m%d-%H%M%S'))
    ap.add_argument('--model', default='sonnet')
    ap.add_argument('--budget', type=int, default=8000)
    ap.add_argument('--workers', type=int, default=4)
    ap.add_argument('--dry-run', action='store_true', help='print contexts and prompt sizes, call no model')
    a = ap.parse_args(argv)
    items = json.loads((ROOT / a.items_file).read_text(encoding='utf-8'))['items']
    if a.items:
        items = [i for i in items if i['id'] in a.items]
    targets = {t['id']: t for t in json.loads((ROOT / 'registry/targets.json').read_text())['targets']}
    base, full = KG(), KG(paragraphs=True)
    kg = {'graph': base, 'graph2': base, 'graph3': full}
    txt = {'text': TextIndex(), 'text_raw': TextIndex(sources_only=True)}
    if not base.has_text:
        sys.exit('upstream/kg/graph_full.json missing: run kg/build.py with the local upstream copy')
    if a.dry_run:
        for i in items:
            t = targets.get(i.get('target'))
            q, h = retrieval_query(i, t), Holdout(i.get('holdout_nodes', []))
            for c, ctx in [(t, txt[t].context(q, a.budget, h)) for t in txt] + [
                    (g, kg[g].context(q, a.budget, h, strategy=STRATEGY[g])) for g in STRATEGY]:
                ids = re.findall(r'^\[([^\]]+)\]', ctx, flags=re.M)
                print(f'{i["id"]:>4} {c:<6} chars={len(ctx):>5} items={len(ids)} first={ids[:4]}')
        return 0
    out = ROOT / 'upstream' / 'bench-runs' / a.run_id
    out.mkdir(parents=True, exist_ok=True)
    jobs = [(i, c) for i in items for c in a.conditions if not (out / f'{i["id"]}-{c}.json').exists()]

    def work(job):
        i, c = job
        try:
            rec = run_one(i, c, kg, txt, targets, a.model, a.budget)
        except Exception as e:  # recorded, not fatal
            rec = {'item': i['id'], 'condition': c, 'error': repr(e)}
        (out / f'{i["id"]}-{c}.json').write_text(json.dumps(rec, indent=1, ensure_ascii=False), encoding='utf-8')
        print(f'{i["id"]:>4} {c:<6} ' + ('ERROR ' + rec['error'] if 'error' in rec else
              f'ctx={rec["context_chars"]:>5} cost=${rec["cost_usd"]:.3f}'
              + (f' validated={rec["validated"]}' if 'validated' in rec else '')), flush=True)
        return rec

    with ThreadPoolExecutor(a.workers) as ex:
        list(ex.map(work, jobs))
    print(f'raw results: {out}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
