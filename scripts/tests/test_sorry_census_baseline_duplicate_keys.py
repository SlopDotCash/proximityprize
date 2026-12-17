"""The sorry baseline must refuse duplicate JSON keys.

Plain `json.loads` keeps the last duplicate silently, so a baseline
carrying two "holes" lists gated `--fail-on-holes` on the second list
while a reader of the baseline saw the first.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    'sorry_census', SCRIPTS / 'sorry_census.py')
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)


class BaselineDuplicateKeyTests(unittest.TestCase):
    def run_main(self, baseline_text):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / 'ArkLib').mkdir()
            baseline = root / 'baseline.json'
            baseline.write_text(baseline_text, encoding='utf-8')
            argv = ['sorry_census.py', '--root', str(root),
                    '--baseline', str(baseline), '--fail-on-holes']
            with mock.patch.object(sys, 'argv', argv):
                return census.main()

    def test_duplicate_holes_key_is_refused(self):
        with self.assertRaises(SystemExit) as caught:
            self.run_main('{"holes": [], "holes": []}')
        self.assertEqual(2, caught.exception.code)

    def test_duplicate_entry_key_is_refused(self):
        with self.assertRaises(SystemExit) as caught:
            self.run_main(
                '{"holes": [{"file": "ArkLib/X.lean",'
                ' "file": "ArkLib/Y.lean", "decl": "foo"}]}')
        self.assertEqual(2, caught.exception.code)

    def test_valid_baseline_still_gates(self):
        self.assertEqual(0, self.run_main('{"holes": []}'))


if __name__ == '__main__':
    unittest.main()
