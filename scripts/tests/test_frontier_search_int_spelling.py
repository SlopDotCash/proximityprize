"""Regression: frontier search integer inputs read plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/p2_written_floors/frontier_search.py"
class FrontierIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)
    def test_non_plain_spellings_refused(self):
        for args in [("+2", "1", "0"), ("2", "1", "0", "--dv1", "1_0"),
                     ("2", "+1", "0"), ("2", "1", "0", "--r1", "+19"),
                     ("2", "1", "0", "--hdiv", "٢٥٦")]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertTrue("invalid plain integer" in r.stderr
                                or "invalid range" in r.stderr, r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("0", "1", "0")
        self.assertIn("RATE must be positive", r.stderr)
if __name__ == "__main__":
    unittest.main()
