"""Regression: dyadic pair collinearity arguments read plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_dyadic_pair_quadratic_collinearity.py"
class DyadicIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)
    def test_non_plain_spellings_refused(self):
        for args in [("+17", "2", "3"), ("17", "0_2", "3"),
                     ("17", "2", " 3"), ("١٧", "2", "3")]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("17", "2", "3")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("p=17 n=2", r.stdout)
if __name__ == "__main__":
    unittest.main()
