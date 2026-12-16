"""Regression: sixteen-list --budget reads plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_sixteen_list_thresholds.py"
class SixteenListIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)
    def test_non_plain_spellings_refused(self):
        for args in [("--budget", "+5"), ("--budget", "0_5"),
                     ("--budget", " 5"), ("--budget", "٥")]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("--budget", "5")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("Rate", r.stdout)
if __name__ == "__main__":
    unittest.main()
