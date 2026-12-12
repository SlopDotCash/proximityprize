"""Argument validation for the two-prime level check.

d = 1 checked no levels at all and printed a clean summary; a composite p or n not dividing p-1 silently produced the same empty-looking result, and an empty rows file passed."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_norms/levels.py"


class LevelsArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=120,
                              cwd=cwd or PROBE.parent)

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result


    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as d:
            rows = Path(d) / "rows.json"; rows.write_text("[]", encoding="utf-8")
            some = Path(d) / "some.json"; some.write_text('[{"case": "II"}]', encoding="utf-8")
            for args in [("16", "1", "97", str(some)), ("16", "4", "100", str(some)),
                         ("16", "4", "101", str(some)), ("15", "4", "97", str(some)),
                         ("16", "4", "97", str(rows)), ("16", "4", "97")]:
                with self.subTest(args=args):
                    self.assert_refused(*args, cwd=d)

    def test_bad_rows_do_not_traceback(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "bad.json"
            for text in ("{", "[]", "[{}]", '[{"case":"I","cls":[[0]]}]',
                         '[{"acc_classes":[[]],"p":17,"g":3,"d":2}]'):
                path.write_text(text, encoding="utf-8")
                self.assert_refused("16", "4", "97", str(path), cwd=d)

    def test_valid_rows_still_work(self):
        with tempfile.TemporaryDirectory() as d:
            rows = Path(d) / "rows.json"; rows.write_text('[{"case": "II"}]', encoding="utf-8")
            result = self.run_probe("16", "4", "97", str(rows), cwd=d)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("Case-I classes=0", result.stdout)


if __name__ == "__main__":
    unittest.main()
