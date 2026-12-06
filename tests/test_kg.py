"""Tests for the knowledge graph, its retrieval interfaces, the briefs and the solution checker.

They read the committed kg/graph.json only, so they run without the local upstream copy.
"""
import json
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'kg'))
from query import KG, Holdout  # noqa: E402
from scripts.check_solution import lint  # noqa: E402

VERIFIED = {'proof_uses', 'depends_on_assumption', 'uses_hypothesis', 'fidelity_checked'}


class GraphTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.kg = KG(ROOT / 'kg' / 'graph.json')

    def test_up_to_date(self):
        r = subprocess.run([sys.executable, 'kg/build.py', '--check'], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_bases(self):
        for e in self.kg.edges:
            self.assertIn(e['basis'], {'machine', 'textual', 'registry', 'heuristic', 'curated'})
            self.assertEqual(e['verified'], e['basis'] == 'machine' and e['type'] in VERIFIED, e)
            if e['basis'] == 'curated':
                self.assertIn(e['review_status'], {'unreviewed', 'reviewed'})

    def test_no_upstream_text_committed(self):
        for n in self.kg.nodes.values():
            if n.get('package') in ('notes-v3', 'openquestions-v5') or n['kind'] == 'passage':
                self.assertFalse({'text', 'source_text'} & set(n), n['id'])

    def test_assumptions_sufficient_only(self):
        res = self.kg.assumptions('decl:pilot:PhilosophyPilot.GoedelV3Plain.g_ex')
        used = sorted(f.rsplit('.', 1)[1] for f in res[0]['hypothesis_fields_used'])
        self.assertEqual(used, ['Ax2a', 'Ax2b', 'Ax3', 'Ax4'])  # Ax1GenBoxTwo is a separate parameter, not a bundle field

    def test_compare_theories(self):
        c = self.kg.compare_theories('OpenQuestions.Ax1GenTwoVariant3Plain', 'OpenQuestions.Ax1GenTwoVariant2')
        self.assertEqual([d['name'] for d in c['differ']], ['Ess'])

    def test_holdout_hides_task_and_status(self):
        nid = 'ex:notes-v3:Notes.ScottVariantHOMLinS4:'
        ex = next(i for i in self.kg.nodes if i.startswith(nid) and self.kg.nodes[i].get('name') == 'T3')
        hold = Holdout([r'^task:scott-t3', r'PhilosophyPilot\.Scott\.T3_'])
        self.assertNotIn('here:', self.kg.render(ex, with_text=False, holdout=hold))
        for strategy in ('dfs', 'bfs'):
            ctx = self.kg.context('Scott T3 S4 countermodel', 4000, hold, strategy=strategy)
            self.assertNotIn('[task:scott-t3', ctx)
            self.assertLessEqual(len(ctx), 4000)

    def test_objections(self):
        objs = self.kg.objections('mod:notes-v3:Notes.GoedelVariantHOML2')
        self.assertTrue(any(o['objection'] == 'arg:modal-collapse-objection' for o in objs))


class InterfaceTests(unittest.TestCase):
    def test_mcp_smoke(self):
        msgs = [{'jsonrpc': '2.0', 'id': 1, 'method': 'initialize', 'params': {}},
                {'jsonrpc': '2.0', 'id': 2, 'method': 'tools/list'},
                {'jsonrpc': '2.0', 'id': 3, 'method': 'tools/call',
                 'params': {'name': 'kg_claim_status', 'arguments': {'name': 'UniqueEss2'}}}]
        r = subprocess.run([sys.executable, 'kg/mcp_server.py'], cwd=ROOT, text=True, capture_output=True,
                           input='\n'.join(json.dumps(m) for m in msgs) + '\n', timeout=120)
        out = [json.loads(line) for line in r.stdout.splitlines()]
        self.assertEqual([o['id'] for o in out], [1, 2, 3])
        self.assertIn('kg_context', [t['name'] for t in out[1]['result']['tools']])
        self.assertFalse(out[2]['result']['isError'])

    def test_briefs_up_to_date(self):
        r = subprocess.run([sys.executable, 'kg/brief.py', '--check'], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout + r.stderr)

    def test_checker_lint(self):
        self.assertEqual(lint('theorem solution : True := trivial'), [])
        for bad in ('theorem solution : True := sorry', 'axiom a : False', 'set_option maxHeartbeats 0',
                    '#eval 1', 'theorem solution : True := by native_decide'):
            self.assertTrue(lint(bad), bad)
        self.assertEqual(lint('-- sorry\ntheorem solution : True := trivial'), [])


if __name__ == '__main__':
    unittest.main()
