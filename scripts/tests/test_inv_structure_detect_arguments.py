"""Argument validation for the structure detector.

A negative record count sliced recs[:-1] and silently dropped the
last record, zero records printed nothing, extra arguments were
dropped, and an empty census file looked like a clean run.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/inv_structure_detect.py"


class InvStructureDetectArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=cwd or ROOT,
        )

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    RECORDS = ('{"w":[0,0,0,0,0,0,0,0],"L":1,"apolar":{"d1":1}}\n'
               '{"w":[1,0,0,0,0,0,0,0],"L":2,"apolar":{"d1":1}}\n')

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            recs = Path(directory) / "recs.jsonl"
            recs.write_text(self.RECORDS, encoding="utf-8")
            empty = Path(directory) / "empty.jsonl"
            empty.write_text("", encoding="utf-8")
            for args in [("8", "2", "1", str(recs), "-1"),
                         ("8", "2", "1", str(recs), "0"),
                         ("8", "2", "1", str(recs), "1", "EXTRA"),
                         ("7", "2", "1", str(recs)),
                         ("8", "8", "1", str(recs)),
                         ("8", "2", "-1", str(recs)),
                         ("8", "2", "1", str(empty)),
                         ("8", "2", "1", str(Path(directory) / "missing.jsonl"))]:
                with self.subTest(args=args):
                    self.assert_refused(*args)

    def test_valid_records_still_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            recs = Path(directory) / "recs.jsonl"
            recs.write_text(self.RECORDS, encoding="utf-8")
            result = self.run_probe("8", "2", "1", str(recs))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("L=2", result.stdout)



if __name__ == "__main__":
    unittest.main()
