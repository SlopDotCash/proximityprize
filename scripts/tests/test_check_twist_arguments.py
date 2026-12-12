"""Argument validation for the twist-inequality checker.

No input file printed "violations 0" for zero certified classes,
and an n that is not a power of two tracebacked on an assert.
"""
import tempfile
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/check_twist.py"


class CheckTwistArguments(unittest.TestCase):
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

    def test_invalid_arguments_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.txt"
            empty.write_text("", encoding="utf-8")
            for args in [("8", "2"), ("7", "2", str(empty)),
                         ("8", "-1", str(empty)),
                         ("8", "2", str(Path(directory) / "missing.txt"))]:
                with self.subTest(args=args):
                    result = self.assert_refused(*args)
                    self.assertNotIn("violations 0", result.stdout)

    def test_valid_empty_input_still_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            empty = Path(directory) / "empty.txt"
            empty.write_text("", encoding="utf-8")
            result = self.run_probe("8", "2", str(empty))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("violations 0", result.stdout)



if __name__ == "__main__":
    unittest.main()
