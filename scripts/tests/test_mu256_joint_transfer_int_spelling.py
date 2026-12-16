"""Regression: mu256 joint-transfer --block/--shifts read plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu256_joint_transfer.py"
class Mu256IntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)
    def test_non_plain_spellings_refused(self):
        for args in [("--block", "+36"), ("--shifts", "0_1"),
                     ("--block", " 36"), ("--shifts", "١")]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertIn("invalid plain integer", r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("--block", "36", "--shifts", "1", "--help")
        self.assertEqual(r.returncode, 0, r.stderr)
if __name__ == "__main__":
    unittest.main()
