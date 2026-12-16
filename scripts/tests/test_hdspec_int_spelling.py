"""Regression: hdspec integer options and --ms read plain decimal only."""
import subprocess, sys, unittest
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdspec_search.py"
class HdspecIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)
    def test_non_plain_spellings_refused(self):
        for args in [("scan", "--rate", "+2"), ("scan", "--d", "1_0"),
                     ("scan", "--m", " 64"), ("scan", "--nexp", "١٨"),
                     ("scan", "--rounds", "+1"),
                     ("trend", "--ms", "+32,48"), ("trend", "--ms", "3_2,48")]:
            with self.subTest(args=args):
                r = self.run_probe(*args)
                self.assertEqual(r.returncode, 2, r.stderr)
                self.assertNotIn("BEST", r.stdout)
                self.assertTrue("invalid plain integer" in r.stderr
                                or "--ms must be" in r.stderr, r.stderr)
    def test_plain_spelling_still_parses(self):
        r = self.run_probe("scan", "--rate", "3", "--rounds", "0")
        self.assertIn("--rate must be a power of two", r.stderr)
if __name__ == "__main__":
    unittest.main()
