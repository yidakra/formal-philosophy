"""Text retrieval baseline: BM25 over chunks of the same corpus the graph is built from.

Usage: python3 kg/textsearch.py QUERY [--budget CHARS] [--holdout PATTERN ...]

Corpus (local only, as it contains upstream text): the two papers' LaTeX sources and the
upstream Lean modules and axioms report, our Lean modules (PhilosophyPilot, bridge,
companion), registry/tasks.json (one chunk per record) and kg/curated.json (one chunk per
concept or argument). Reports and benchmark files are excluded from both retrievers.

Holdout: the same node-id patterns as kg/query.py. A chunk is hidden when it is the record
of a hidden node (registry task, curated entry) or when its line range overlaps the source
span of a hidden declaration.
"""
import argparse
import json
import math
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from query import Holdout, tokens  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
MAX_CHUNK = 1200
PKG_DIR = {'notes-v3': 'upstream/arxiv-2609.26806v3/anc',
           'openquestions-v5': 'upstream/arxiv-2609.36279v5/anc/OpenQuestions/lean',
           'pilot': '.', 'bridge': 'bridge', 'companion': 'companion'}
OWN = {'pilot', 'bridge', 'companion'}


def rel(p):
    return str(Path(p).resolve().relative_to(ROOT))


def chunk_lines(path, kind, starts):
    """Split a file into chunks at lines where `starts(line)` holds, merging small pieces."""
    lines = Path(path).read_text(encoding='utf-8').splitlines()
    pieces, cur = [], [0]
    for i, l in enumerate(lines):
        if i and starts(l, lines[i - 1]):
            pieces.append(cur)
            cur = [i]
        else:
            cur.append(i)
    pieces.append(cur)
    out, buf = [], []
    for p in pieces:
        if buf and sum(len(lines[i]) + 1 for i in buf + p) > MAX_CHUNK:
            out.append(buf)
            buf = []
        buf = buf + p
        while sum(len(lines[i]) + 1 for i in buf) > MAX_CHUNK * 2:
            out.append(buf[:len(buf) // 2])
            buf = buf[len(buf) // 2:]
    if buf:
        out.append(buf)
    res = []
    for b in out:
        text = '\n'.join(lines[i] for i in b).strip()
        if text:
            res.append({'id': f'{rel(path)}:{b[0] + 1}-{b[-1] + 1}', 'kind': kind, 'file': rel(path),
                        'line': b[0] + 1, 'end_line': b[-1] + 1, 'text': text})
    return res


LEAN_START = re.compile(r'^(/--|/-!|theorem|lemma|def|abbrev|axiom|structure|example|namespace|section|@\[|private|noncomputable|instance|--)')


def corpus():
    chunks = []
    for src in ('upstream/arxiv-2609.26806v3/main.tex', 'upstream/arxiv-2609.36279v5/main.tex'):
        chunks += chunk_lines(ROOT / src, 'paper', lambda l, prev: not prev.strip() and l.strip() != '')
    for pkg, d in PKG_DIR.items():
        base = ROOT / d
        globs = {'notes-v3': ['Notes/*.lean', 'tools/axioms-report.txt'],
                 'openquestions-v5': ['OpenQuestions/*.lean', 'Separation.lean'],
                 'pilot': ['PhilosophyPilot/*.lean'], 'bridge': ['Bridge/*.lean'],
                 'companion': ['Companion/*.lean']}[pkg]
        for gpat in globs:
            for f in sorted(base.glob(gpat)):
                if f.suffix == '.txt':
                    chunks += chunk_lines(f, 'axioms-report', lambda l, prev: l.startswith('== '))
                else:
                    chunks += chunk_lines(f, 'lean', lambda l, prev: bool(LEAN_START.match(l)) and not
                                          prev.startswith(('/--', '--')))
    reg = json.loads((ROOT / 'registry/tasks.json').read_text(encoding='utf-8'))
    for key, pre in (('theories', 'theory'), ('premises', 'premise'), ('tasks', 'task'),
                     ('candidate_targets', 'cand')):
        for r in reg.get(key, []):
            chunks.append({'id': f'{pre}:{r["id"]}', 'kind': 'registry', 'node': f'{pre}:{r["id"]}',
                           'file': 'registry/tasks.json', 'text': json.dumps(r, ensure_ascii=False, indent=0)})
    cur = json.loads((ROOT / 'kg/curated.json').read_text(encoding='utf-8'))
    for c in cur['concepts']:
        chunks.append({'id': f'concept:{c["id"]}', 'kind': 'curated', 'node': f'concept:{c["id"]}',
                       'file': 'kg/curated.json', 'text': f'{c["label"]}: {c["summary"]}'})
    for a in cur['arguments']:
        rels = [f'{r["type"]} {r["target"]}' for r in cur['relations'] if r['source'] == f'arg:{a["id"]}']
        cites = [f'{c["source"]} {c["file"]} {c["line"]}-{c["end_line"]}' for c in a['cites']]
        chunks.append({'id': f'arg:{a["id"]}', 'kind': 'curated', 'node': f'arg:{a["id"]}',
                       'file': 'kg/curated.json',
                       'text': f'{a["id"]} ({a["kind"]}): {a["summary"]} Relations: {"; ".join(rels)}. '
                               f'Cites: {"; ".join(cites)}.'})
    return chunks


def decl_spans():
    """node id -> (file, line, end_line) for every indexed declaration."""
    spans = {}
    for pkg in PKG_DIR:
        f = ROOT / 'upstream' / 'index' / f'{pkg}.json'
        if not f.exists():
            continue
        data = json.loads(f.read_text(encoding='utf-8'))
        for m in data['modules']:
            path = rel(ROOT / PKG_DIR[pkg] / (m['module'].replace('.', '/') + '.lean'))
            for d in m['declarations']:
                pos = d.get('pos') or {}
                if pos.get('line'):
                    qual = d['name'] if pkg in OWN else f'{m["module"]}.{d["name"]}'
                    spans[f'decl:{pkg}:{qual}'] = (path, pos['line'], pos.get('end_line') or pos['line'])
        for ex in data.get('anonymous_examples', []):
            path = rel(ROOT / PKG_DIR[pkg] / (ex['module'].replace('.', '/') + '.lean'))
            n = ex['statement'].count('\n')
            spans[f'ex:{pkg}:{ex["module"]}:{ex["line"]}'] = (path, ex['line'], ex['line'] + n)
    return spans


class TextIndex:
    k1, b = 1.5, 0.75

    def __init__(self, sources_only=False):
        """sources_only: the papers and upstream Lean only, without our Lean, registry or curated
        entries (the benchmark's text_raw ablation: retrieval without the accumulated records)."""
        self.chunks = [c for c in corpus() if not sources_only or c['file'].startswith('upstream/')]
        self.tf = [Counter(tokens(c['text'])) for c in self.chunks]
        self.len = [sum(t.values()) for t in self.tf]
        self.avg = sum(self.len) / max(1, len(self.len))
        df = Counter()
        for t in self.tf:
            df.update(t.keys())
        n = len(self.chunks)
        self.idf = {t: math.log(1 + (n - c + 0.5) / (c + 0.5)) for t, c in df.items()}
        self.spans = decl_spans()

    def hidden(self, holdout):
        if not holdout:
            return set()
        by_file = defaultdict(list)
        for nid, (f, a, z) in self.spans.items():
            if holdout.hides(nid):
                by_file[f].append((a, z))
        out = set()
        for i, c in enumerate(self.chunks):
            if c.get('node') and holdout.hides(c['node']):
                out.add(i)
            for a, z in by_file.get(c.get('file'), []):
                if c.get('line') and not (c['end_line'] < a or c['line'] > z):
                    out.add(i)
        return out

    def search(self, query, k=20, holdout=None):
        q = set(tokens(query))
        hide = self.hidden(holdout)
        scores = []
        for i, tf in enumerate(self.tf):
            if i in hide:
                continue
            s = 0.0
            for t in q:
                f = tf.get(t)
                if f:
                    s += self.idf[t] * f * (self.k1 + 1) / (f + self.k1 * (1 - self.b + self.b * self.len[i] / self.avg))
            if s > 0:
                scores.append((s, i))
        scores.sort(key=lambda x: (-x[0], x[1]))
        return [(round(s, 3), self.chunks[i]) for s, i in scores[:k]]

    def context(self, query, budget=8000, holdout=None):
        parts, used = [], 0
        for _, c in self.search(query, k=60, holdout=holdout):
            block = f'[{c["id"]}]\n{c["text"]}'
            if used + len(block) + 1 > budget:
                continue
            parts.append(block)
            used += len(block) + 1
        return '\n'.join(parts)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('query', nargs='+')
    ap.add_argument('--budget', type=int, default=8000)
    ap.add_argument('--holdout', nargs='*', default=[])
    a = ap.parse_args(argv)
    print(TextIndex().context(' '.join(a.query), a.budget, Holdout(a.holdout)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
