"""Validate the task registry.

Usage: python3 scripts/check_registry.py [--lean]

Without --lean, checks structure only: ids, references between tasks, theories and premises,
file paths, and that each declaration is declared in its file. This is not a Lean or
philosophy checker.

With --lean (requires a built package: `lake build`), also runs `#print axioms` on every
`machine_checked` declaration and requires that it use no `sorryAx` and no axiom beyond
propext, Classical.choice and Quot.sound, and that the reported set equal the recorded
`evidence.axioms`.
"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STANDARD_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
KINDS = {'proof', 'countermodel', 'assumption_analysis', 'formalization', 'reviewed_argument'}
STATUSES = {'draft_uncompiled', 'machine_checked', 'review_pending', 'verified', 'rejected'}
DEPENDENCY_READINGS = {'sufficient', 'not_sufficient_relative_to_retained', 'necessary_relative_to_retained'}
RELATION_TYPES = {'complements', 'reproduces', 'follows_from', 'challenges', 'revises', 'refutes', 'generalizes',
                  'addresses'}
CANDIDATE_STATUSES = {'unfrozen_candidate', 'frozen'}
REQUIRED = ('id', 'kind', 'status', 'theory', 'claim', 'context', 'declaration', 'file', 'source',
            'expected_credit', 'premises', 'dependency_reading', 'evidence')


def declared_in(name, text):
    short = name.rsplit('.', 1)[-1]
    return re.search(rf'^\s*(?:@\[[^\]]*\]\s*)?(?:theorem|lemma|def|abbrev|structure)\s+{re.escape(short)}\b',
                     text, re.M) is not None


def validate(data, root=ROOT):
    assert data['schema_version'] == 2, 'unsupported schema version'
    theories = {t['id'] for t in data.get('theories', [])}
    premises = {p['id'] for p in data.get('premises', [])}
    for p in data.get('premises', []):
        assert p['theory'] in theories, f'premise {p["id"]}: unknown theory'
    tasks = data['tasks']
    ids = {t['id'] for t in tasks}
    assert len(ids) == len(tasks), 'duplicate task id'
    for t in tasks:
        missing = [k for k in REQUIRED if k not in t or (t[k] in ('', None) and k != 'premises')]
        assert not missing, f'{t.get("id")}: missing {missing}'
        assert t['kind'] in KINDS, f'{t["id"]}: bad kind'
        assert t['status'] in STATUSES, f'{t["id"]}: bad status'
        assert t['theory'] in theories, f'{t["id"]}: unknown theory'
        assert t['dependency_reading'] in DEPENDENCY_READINGS, f'{t["id"]}: bad dependency_reading'
        assert set(t['premises']) <= premises, f'{t["id"]}: unknown premise'
        assert set(t.get('related', [])) <= ids, 'unknown related task'
        for r in t.get('relations', []):
            assert r['type'] in RELATION_TYPES, f'{t["id"]}: bad relation type'
            assert r['target'] in ids or r['target'].startswith('upstream:'), f'{t["id"]}: bad relation target'
        file = (root / t['file']).resolve()
        assert file.is_relative_to(root) and file.is_file(), 'invalid file path'
        assert declared_in(t['declaration'], file.read_text(encoding='utf-8')), \
            f'{t["id"]}: {t["declaration"]} not declared in {t["file"]}'
        assert t['source'].startswith('https://')
        if t['status'] in ('machine_checked', 'verified'):
            axs = set(t['evidence'].get('axioms', ['?']))
            assert axs <= STANDARD_AXIOMS, f'{t["id"]}: nonstandard axioms recorded'
    cand_ids = set()
    for c in data.get('candidate_targets', []):
        assert c['id'] not in ids and c['id'] not in cand_ids, f'{c["id"]}: duplicate id'
        assert c['status'] in CANDIDATE_STATUSES, f'{c["id"]}: bad candidate status'
        cand_ids.add(c['id'])
    return len(tasks)


def lake():
    for c in (shutil.which('lake'), os.path.expanduser('~/.elan/bin/lake')):
        if c and os.path.exists(c):
            return c
    sys.exit('lake not found')


def check_axioms(data, root=ROOT):
    checked = [t for t in data['tasks'] if t['status'] in ('machine_checked', 'verified')]
    src = 'import PhilosophyPilot\n' + ''.join(f'#print axioms {t["declaration"]}\n' for t in checked)
    with tempfile.NamedTemporaryFile('w', suffix='.lean', delete=False, encoding='utf-8') as f:
        f.write(src)
        path = f.name
    try:
        out = subprocess.run([lake(), 'env', 'lean', path], cwd=root, capture_output=True, text=True)
    finally:
        os.unlink(path)
    if out.returncode != 0:
        sys.exit(f'lean failed:\n{out.stdout}{out.stderr}')
    found = {}
    for m in re.finditer(r"'(\S+?)' depends on axioms: \[([^\]]*)\]", out.stdout):
        found[m.group(1)] = {a.strip() for a in m.group(2).split(',')}
    for m in re.finditer(r"'(\S+?)' does not depend on any axioms", out.stdout):
        found[m.group(1)] = set()
    errors = []
    for t in checked:
        axs = found.get(t['declaration'])
        if axs is None:
            errors.append(f'{t["id"]}: no axiom report')
        elif 'sorryAx' in axs or not axs <= STANDARD_AXIOMS:
            errors.append(f'{t["id"]}: inadmissible axioms {sorted(axs)}')
        elif axs != set(t['evidence']['axioms']):
            errors.append(f'{t["id"]}: recorded {sorted(t["evidence"]["axioms"])}, found {sorted(axs)}')
    return len(checked), errors


if __name__ == '__main__':
    data = json.loads((ROOT / 'registry/tasks.json').read_text(encoding='utf-8'))
    count = validate(data)
    print(f'{count} task records structurally valid.')
    if '--lean' in sys.argv:
        n, errors = check_axioms(data)
        for e in errors:
            print('ERROR', e)
        if errors:
            sys.exit(1)
        print(f'{n} machine-checked declarations: axioms admissible and as recorded.')
    else:
        print('No proofs checked (run with --lean).')
