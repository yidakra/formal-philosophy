"""Validate registry structure only. This is not a Lean or philosophy checker."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

def validate(data, root=ROOT):
    assert data['schema_version'] == 1
    tasks = data['tasks']
    ids = {t['id'] for t in tasks}
    assert len(ids) == len(tasks), 'duplicate task id'
    for t in tasks:
        assert all(t.get(k) for k in ('id','kind','status','claim','context','declaration','file','source','expected_credit'))
        assert t['kind'] in {'proof','countermodel','assumption_analysis','formalization','reviewed_argument'}
        assert t['status'] in {'draft_uncompiled','review_pending','verified','rejected'}
        assert set(t.get('related', [])) <= ids, 'unknown related task'
        file = (root / t['file']).resolve()
        assert file.is_relative_to(root) and file.is_file(), 'invalid file path'
        assert t['source'].startswith('https://')
    return len(tasks)

if __name__ == '__main__':
    count = validate(json.loads((ROOT/'registry/tasks.json').read_text()))
    print(f'{count} task records structurally valid; no proofs checked.')
