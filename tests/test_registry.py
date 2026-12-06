import copy
import json
import unittest
from scripts.check_registry import ROOT, validate


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT / 'registry/tasks.json').read_text())

    def test_baseline(self):
        self.assertEqual(validate(self.data), 30)

    def test_duplicate(self):
        self.data['tasks'].append(copy.deepcopy(self.data['tasks'][0]))
        with self.assertRaises(AssertionError):
            validate(self.data)

    def test_invalid_related(self):
        self.data['tasks'][0]['related'] = ['missing']
        with self.assertRaises(AssertionError):
            validate(self.data)

    def test_invalid_relation_target(self):
        self.data['tasks'][0]['relations'] = [{'type': 'reproduces', 'target': 'missing'}]
        with self.assertRaises(AssertionError):
            validate(self.data)

    def test_invalid_file(self):
        self.data['tasks'][0]['file'] = '../outside.lean'
        with self.assertRaises(AssertionError):
            validate(self.data)

    def test_unknown_premise(self):
        self.data['tasks'][2]['premises'].append('scott.A9')
        with self.assertRaises(AssertionError):
            validate(self.data)

    def test_declaration_must_exist(self):
        self.data['tasks'][2]['declaration'] = 'PhilosophyPilot.Scott.noSuchTheorem'
        with self.assertRaises(AssertionError):
            validate(self.data)

    def test_checked_result_rejects_nonstandard_axiom(self):
        self.data['tasks'][2]['evidence']['axioms'].append('sorryAx')
        with self.assertRaises(AssertionError):
            validate(self.data)


if __name__ == '__main__':
    unittest.main()
