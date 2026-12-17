"""Argument validation for the degenerate-centre search.

restarts <= 0 printed {} and exited 0, extra arguments were
dropped, and an empty weight window tracebacked in randrange.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/list_inverse_theorem/inv_degenerate_search.py"


class InvDegenerateSearchArguments(unittest.TestCase):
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
        for args in [("8", "2", "0", "1"), ("8", "2", "-3", "1"),
                     ("8", "2", "1", "1", "EXTRA"), ("7", "2", "1", "1"),
                     ("8", "4", "1", "1"), ("8", "2", "1")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("{}", result.stdout)

    def test_valid_search_still_runs(self):
        result = self.run_probe("8", "2", "1", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("{3:", result.stdout)



if __name__ == "__main__":
    unittest.main()
