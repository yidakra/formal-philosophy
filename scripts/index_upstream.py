"""Build the declaration index of the upstream Lean packages and cross-check it.

Usage: python3 scripts/index_upstream.py [--package ID ...] [--no-build]

For each package in PACKAGES (unpacked by scripts/fetch_upstream.py):
  1. `lake build` it as shipped (unless --no-build);
  2. run tools/DeclIndex.lean, which imports each module in a fresh environment and reports
     every named constant with its kind, type and `collectAxioms` closure;
  3. parse the anonymous `example`s closed by the `countermodel` / `openproblem` markers
     (upstream's counterparts of Isabelle `oops`), with the name and annotation given in
     the comment line above each;
  4. compare the axiom sets with the package's own `tools/axioms-report.txt`, if any.

Writes the full index, statements included, to upstream/index/<id>.json (local only, as
the upstream sources are), and a metadata summary to index/<id>.json: names, kinds,
source lines, axiom sets, statement hashes and short source-status annotations. Full upstream
statements and docstrings are omitted.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DECL_INDEX = ROOT / 'tools' / 'DeclIndex.lean'
STD = {'propext', 'Classical.choice', 'Quot.sound'}

PACKAGES = {
    'notes-v3': {
        'source': 'arxiv-2609.26806v3',
        'dir': 'upstream/arxiv-2609.26806v3/anc',
        'module_globs': [('Notes', 'Notes/*.lean')],
        'axioms_report': 'tools/axioms-report.txt',
    },
    'openquestions-v5': {
        'source': 'arxiv-2609.36279v5',
        'dir': 'upstream/arxiv-2609.36279v5/anc/OpenQuestions/lean',
        'module_globs': [('OpenQuestions', 'OpenQuestions/*.lean'), ('', 'Separation.lean')],
        'axioms_report': None,
    },
    # Our own packages. `pilot` has no upstream text, so its full index is committed.
    # `bridge` and `companion` state upstream statements, so only their summary is.
    'pilot': {
        'source': None, 'own': True,
        'dir': '.',
        'module_globs': [('PhilosophyPilot', 'PhilosophyPilot/*.lean')],
        'axioms_report': None,
    },
    'bridge': {
        'source': None,
        'dir': 'bridge',
        'module_globs': [('Bridge', 'Bridge/*.lean')],
        'axioms_report': None,
    },
    'companion': {
        'source': None,
        'dir': 'companion',
        'module_globs': [('Companion', 'Companion/*.lean')],
        'axioms_report': None,
    },
}

MARKERS = ('countermodel', 'openproblem')
MARKER_STATUS = {'countermodel': 'refuted_in_source', 'openproblem': 'open_in_source'}
COMMENT_RE = re.compile(r'^--\s*(?P<name>[A-Za-z][\w\']*)\s*(?::\s*(?P<formula>.*?))?\s{2,}--\s*(?P<note>.*)$')


def lake():
    for c in (shutil.which('lake'), os.path.expanduser('~/.elan/bin/lake')):
        if c and os.path.exists(c):
            return c
    sys.exit('lake not found: install elan (see README)')


def modules(pkg_dir, globs):
    mods = []
    for prefix, pattern in globs:
        for f in sorted(pkg_dir.glob(pattern)):
            mods.append(f'{prefix}.{f.stem}' if prefix else f.stem)
    return mods


def module_path(pkg_dir, mod):
    return pkg_dir / (mod.replace('.', '/') + '.lean')


def parse_examples(path):
    """Anonymous examples closed by a countermodel/openproblem marker."""
    lines = path.read_text(encoding='utf-8').splitlines()
    out, i = [], 0
    while i < len(lines):
        if not lines[i].startswith('example'):
            i += 1
            continue
        start, block = i, [lines[i]]
        while not any(re.search(rf'\b{m}\b', block[-1]) for m in MARKERS) and i + 1 < len(lines) \
                and lines[i + 1].startswith((' ', '\t')):
            i += 1
            block.append(lines[i])
        text = '\n'.join(block)
        marker = next((m for m in MARKERS if re.search(rf'\bby\s+{m}\b', text)), None)
        prev = lines[start - 1] if start > 0 else ''
        m = COMMENT_RE.match(prev)
        statement = re.sub(r'\s*:=\s*by\s+\w+\s*$', '', text.strip(), flags=re.S)
        out.append({
            'source_name': m.group('name') if m else None,
            'line': start + 1,
            'marker': marker,
            'status_in_source': MARKER_STATUS.get(marker, 'unmarked_example'),
            'annotation': m.group('note').strip() if m else None,
            'statement': statement,
            'statement_sha256': hashlib.sha256(statement.encode()).hexdigest(),
        })
        i += 1
    return out


def parse_imports(path):
    """Module names imported by a Lean file (names only)."""
    out = []
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^import\s+(.+)$', line)
        if m:
            out.extend(m.group(1).split())
        elif line.strip() and not line.startswith(('--', '/-', 'prelude', 'module')) and out:
            break
    return out


def parse_axioms_report(path):
    table, mod = {}, None
    for line in path.read_text(encoding='utf-8').splitlines():
        if line.startswith('== '):
            mod = line[3:].strip()
            table[mod] = {}
        elif line.strip() and mod:
            parts = line.split()
            table[mod][parts[0]] = sorted(parts[1:])
    return table


def run_index(pkg_dir, mods):
    proc = subprocess.run([lake(), 'env', 'lean', '--run', str(DECL_INDEX), *mods],
                          cwd=pkg_dir, capture_output=True, text=True)
    if proc.returncode != 0:
        sys.exit(f'DeclIndex failed in {pkg_dir}:\n{proc.stderr[-4000:]}')
    return [json.loads(l) for l in proc.stdout.splitlines() if l.strip()]


def compare(index, report):
    """Axiom sets (standard three removed) of our index against upstream's report."""
    agree, differ, missing_in_report, missing_in_index = 0, [], [], []
    ours = {}
    for m in index:
        short = m['module'].split('.', 1)[-1]
        ours[short] = {d['name']: sorted(set(d['axioms']) - STD)
                       for d in m['declarations'] if d['kind'] == 'theorem'}
    for mod, thms in report.items():
        for name, axs in thms.items():
            mine = ours.get(mod, {}).get(name)
            if mine is None:
                missing_in_index.append(f'{mod}.{name}')
            elif mine == axs:
                agree += 1
            else:
                differ.append({'decl': f'{mod}.{name}', 'report': axs, 'index': mine})
    for mod, thms in ours.items():
        for name in thms:
            if name not in report.get(mod, {}):
                missing_in_report.append(f'{mod}.{name}')
    return {'agree': agree, 'differ': differ,
            'in_index_not_in_report': missing_in_report,
            'in_report_not_in_index': missing_in_index}


def summarize(index, examples):
    kinds, sorry_named, nonstd = {}, [], set()
    for m in index:
        for d in m['declarations']:
            kinds[d['kind']] = kinds.get(d['kind'], 0) + 1
            if d['uses_sorry']:
                sorry_named.append(f"{m['module']}.{d['name']}")
            if d['kind'] == 'axiom':
                nonstd.add(d['name'])
    ex_status = {}
    for ex in examples:
        ex_status[ex['status_in_source']] = ex_status.get(ex['status_in_source'], 0) + 1
    return {'modules': len(index), 'declarations_by_kind': kinds,
            'named_declarations_using_sorry': sorry_named,
            'distinct_postulate_names': sorted(nonstd),
            'anonymous_examples': len(examples), 'examples_by_status': ex_status}


def public_view(pkg_id, cfg, lock_src, index, examples, summary, comparison):
    def decl(d):
        return {'name': d['name'], 'kind': d['kind'], 'private': d.get('private', False),
                'line': (d.get('pos') or {}).get('line'),
                'nonstandard_axioms': d['nonstandard_axioms'], 'uses_sorry': d['uses_sorry'],
                'statement_sha256': hashlib.sha256(d['type'].encode()).hexdigest(),
                'type_consts': d.get('type_consts', []), 'value_consts': d.get('value_consts', []),
                'value_hash': d.get('value_hash', '')}
    return {
        'package': pkg_id,
        'source': ({k: lock_src[k] for k in ('id', 'abstract_url', 'sha256', 'version')}
                   if lock_src else {'id': 'this-repository'}),
        'lean_toolchain': (ROOT / cfg['dir'] / 'lean-toolchain').read_text().strip(),
        'note': 'Generated by scripts/index_upstream.py. Statement text omitted (redistribution '
                'pending clarification); statement_sha256 hashes the printed type of a named '
                'declaration, or the source text of an anonymous example.',
        'summary': summary,
        'axioms_report_comparison': comparison,
        'modules': [{'module': m['module'], 'imports': m.get('imports', []),
                     'declarations': sorted((decl(d) for d in m['declarations']),
                                            key=lambda x: (x['line'] or 0, x['name']))}
                    for m in index],
        'anonymous_examples': [{k: ex[k] for k in ('module', 'source_name', 'line', 'marker',
                                                   'status_in_source', 'annotation',
                                                   'statement_sha256')}
                               for ex in examples],
    }


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--package', nargs='*', choices=sorted(PACKAGES))
    ap.add_argument('--no-build', action='store_true')
    args = ap.parse_args(argv)
    lock = {s['id']: s for s in json.loads((ROOT / 'provenance/upstream.lock.json').read_text())['sources']}
    for pkg_id in args.package or sorted(PACKAGES):
        cfg = PACKAGES[pkg_id]
        pkg_dir = ROOT / cfg['dir']
        if not pkg_dir.is_dir():
            sys.exit(f'{pkg_dir} missing: run scripts/fetch_upstream.py first')
        if not args.no_build:
            subprocess.run([lake(), 'build'], cwd=pkg_dir, check=True, capture_output=True)
        mods = modules(pkg_dir, cfg['module_globs'])
        index = run_index(pkg_dir, mods)
        for m in index:
            m['imports'] = parse_imports(module_path(pkg_dir, m['module']))
        examples = []
        for mod in mods:
            for ex in parse_examples(module_path(pkg_dir, mod)):
                examples.append({'module': mod, **ex})
        summary = summarize(index, examples)
        comparison = None
        if cfg['axioms_report']:
            comparison = compare(index, parse_axioms_report(pkg_dir / cfg['axioms_report']))
        local = ROOT / 'upstream' / 'index' / f'{pkg_id}.json'
        local.parent.mkdir(parents=True, exist_ok=True)
        local.write_text(json.dumps({'package': pkg_id, 'summary': summary,
                                     'axioms_report_comparison': comparison,
                                     'modules': index, 'anonymous_examples': examples},
                                    indent=1, ensure_ascii=False))
        public = ROOT / 'index' / f'{pkg_id}.json'
        public.parent.mkdir(parents=True, exist_ok=True)
        if cfg.get('own'):
            public.write_text(json.dumps({'package': pkg_id, 'source': {'id': 'this-repository'},
                                          'summary': summary, 'modules': index},
                                         indent=1, ensure_ascii=False) + '\n')
        else:
            public.write_text(json.dumps(public_view(pkg_id, cfg, lock.get(cfg['source']), index,
                                                     examples, summary, comparison),
                                         indent=1, ensure_ascii=False) + '\n')
        print(f'== {pkg_id}')
        print(json.dumps(summary, indent=1))
        if comparison:
            print('axioms-report comparison:', json.dumps(
                {k: (v if isinstance(v, int) else len(v)) for k, v in comparison.items()}))
    return 0


if __name__ == '__main__':
    sys.exit(main())
