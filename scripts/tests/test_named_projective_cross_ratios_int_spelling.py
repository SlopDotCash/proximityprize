"""Regression: named projective cross-ratios --order reads plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_named_projective_cross_ratios.py"
class NamedProjectiveCrossRatiosIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, "-S", str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)
    def test_non_plain_spellings_refused(self):
        for value in ("+256", "0_256", " 256", "٢٥٦"):
            with self.subTest(value=value):
                r = self.run_probe("--order", value)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("--order", "256", "--help")
        self.assertEqual(r.returncode, 0, r.stderr)
if __name__ == "__main__":
    unittest.main()
