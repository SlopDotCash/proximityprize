"""Regression: edge-matching v/--construct read plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_edge_matching_z3.py"
class EdgeMatchingIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)
    def test_non_plain_spellings_refused(self):
        for args in [("+5",), ("--construct", "0_5"), (" 5",), ("٥",)]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("5", "--help")
        self.assertEqual(r.returncode, 0, r.stderr)
if __name__ == "__main__":
    unittest.main()
