"""Regression: --jobs/--grid read plain decimal digits only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_monomial_mu128_mu256.py"
class QuarterMonomialIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, "-S", str(PROBE), *args],
                              capture_output=True, text=True, timeout=30)
    def test_non_plain_spellings_refused(self):
        for args in [("--jobs", "+4"), ("--jobs", "1_0"), ("--jobs", " 4"),
                     ("--jobs", "٤"), ("--grid", "+128"), ("--grid", "1_28")]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("--jobs", "0")
        self.assertIn("--jobs must be positive", r.stderr)
if __name__ == "__main__":
    unittest.main()
