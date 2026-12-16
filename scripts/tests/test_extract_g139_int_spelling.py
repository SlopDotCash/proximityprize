"""Regression tests: extract_g139 integer options read plain decimal digits only."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/extract_g139_phi_collision_witnesses.py"


class ExtractG139IntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        for flag in ("--n", "--p", "--r", "--s"):
            for spelling in ("+4", "1_0", " 4", "٤"):
                with self.subTest(flag=flag, spelling=spelling):
                    result = self.run_probe(flag, spelling)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        result = self.run_probe("--n", "4")
        self.assertNotEqual(result.returncode, 2, result.stderr)
        self.assertIn("custom extraction requires", result.stderr)


if __name__ == "__main__":
    unittest.main()
