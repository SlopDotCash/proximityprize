"""Regression: quarter mu32 unit sieve --rank-prime reads plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_mu32_unit_sieve.py"
class QuarterMu32UnitSieveIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, "-S", str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)
    def test_non_plain_spellings_refused(self):
        for value in ("+101", "0_101", " 101", "١٠١"):
            with self.subTest(value=value):
                r = self.run_probe("--rank-prime", value)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("--rank-prime", "101", "--help")
        self.assertEqual(r.returncode, 0, r.stderr)
if __name__ == "__main__":
    unittest.main()
