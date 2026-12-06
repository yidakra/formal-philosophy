import io
import tarfile
import tempfile
import unittest
from pathlib import Path

from scripts.fetch_upstream import check_members
from scripts.index_upstream import parse_examples, parse_axioms_report
from scripts.lint_lean import lint_file, strip_comments_and_strings


def tar_with(name, kind=tarfile.REGTYPE):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode='w') as t:
        info = tarfile.TarInfo(name)
        info.type = kind
        t.addfile(info, io.BytesIO(b''))
    buf.seek(0)
    return tarfile.open(fileobj=buf)


class FetchTests(unittest.TestCase):
    def test_safe_member(self):
        check_members(tar_with('anc/Notes/A.lean'))

    def test_rejects_traversal(self):
        for bad in ('../x', '/etc/passwd', 'a/../../x'):
            with self.assertRaises(ValueError):
                check_members(tar_with(bad))

    def test_rejects_links(self):
        with self.assertRaises(ValueError):
            check_members(tar_with('link', tarfile.SYMTYPE))


class LintTests(unittest.TestCase):
    def test_comments_and_strings_ignored(self):
        src = '-- sorry here\n/- axiom /- nested sorry -/ -/\ndef s := "sorry"\ntheorem t : True := trivial\n'
        self.assertNotIn('sorry', strip_comments_and_strings(src))

    def test_flags(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / 'X.lean'
            p.write_text('axiom a : False\ntheorem t : True := by sorry\n#eval IO.println 1\n')
            hits = lint_file(p)['hits']
            self.assertEqual(len(hits['axiom']), 1)
            self.assertEqual(len(hits['unsound']), 1)
            self.assertTrue(hits['exec'])


class IndexParseTests(unittest.TestCase):
    def test_examples(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / 'M.lean'
            p.write_text('theorem a : True := trivial\n'
                         '-- T3 : ⌊□ p⌋   -- `nitpick[card i=2]`: countermodel found\n'
                         'example : ⌊□ p⌋ := by countermodel\n'
                         '-- U : q      -- Unclear, open question\n'
                         'example (x : e) :\n    q x := by openproblem\n')
            ex = parse_examples(p)
            self.assertEqual([e['source_name'] for e in ex], ['T3', 'U'])
            self.assertEqual([e['status_in_source'] for e in ex], ['refuted_in_source', 'open_in_source'])
            self.assertEqual(ex[0]['line'], 3)

    def test_axioms_report(self):
        with tempfile.TemporaryDirectory() as d:
            p = Path(d) / 'r.txt'
            p.write_text('== Mod\n  Th1              B A\n  Th2\n')
            self.assertEqual(parse_axioms_report(p), {'Mod': {'Th1': ['A', 'B'], 'Th2': []}})


if __name__ == '__main__':
    unittest.main()
