import copy
import json
import unittest
from scripts.check_registry import ROOT, validate

class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.data = json.loads((ROOT/'registry/tasks.json').read_text())
    def test_baseline(self):
        self.assertEqual(validate(self.data), 2)
    def test_duplicate(self):
        self.data['tasks'].append(copy.deepcopy(self.data['tasks'][0]))
        with self.assertRaises(AssertionError): validate(self.data)
    def test_invalid_relation(self):
        self.data['tasks'][0]['related'] = ['missing']
        with self.assertRaises(AssertionError): validate(self.data)
    def test_invalid_file(self):
        self.data['tasks'][0]['file'] = '../outside.lean'
        with self.assertRaises(AssertionError): validate(self.data)

if __name__ == '__main__': unittest.main()
