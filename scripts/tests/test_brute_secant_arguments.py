"""Argument validation for the exhaustive MCA secant probe.

e > n has no e-subsets and reported maxbad=0, a composite q has no
F_q inverses, a bogus mode tracebacked in int(mode), and extra
arguments were silently dropped.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/p1mcahalf/brute_secant.py"


class BruteSecantArguments(unittest.TestCase):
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
        for args in [("13", "6", "2", "9"), ("13", "6", "2", "-1"),
                     ("21", "5", "1", "2"), ("13", "6", "3", "2"),
                     ("13", "6", "2", "2", "bogus"),
                     ("13", "6", "2", "2", "smooth", "EXTRA"),
                     ("13", "6", "2"), ("x", "6", "2", "2")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("maxbad", result.stdout)

    def test_valid_probe_still_runs(self):
        result = self.run_probe("13", "6", "2", "2")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("maxbad=6", result.stdout)



if __name__ == "__main__":
    unittest.main()
