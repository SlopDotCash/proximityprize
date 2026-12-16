"""Regression tests: sampler integer options read plain decimal digits only."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SAMPLER = ROOT / "scripts/proximity_prize_mca_sampler.py"


class McaSamplerIntSpelling(unittest.TestCase):
    def run_sampler(self, *args):
        return subprocess.run(
            [sys.executable, str(SAMPLER), *args],
            capture_output=True, text=True, timeout=60,
        )

    def test_non_plain_spellings_are_refused(self):
        for spelling in ("+101", "10_1", " 101", "١٠١"):
            with self.subTest(spelling=spelling):
                result = self.run_sampler("--q", spelling)
                self.assertEqual(result.returncode, 2, result.stderr)
                self.assertIn("invalid plain integer", result.stderr)
        for option in ("--n", "--k", "--pairs-per-family", "--seed"):
            result = self.run_sampler(option, "+1")
            self.assertEqual(result.returncode, 2, result.stderr)
            self.assertIn("invalid plain integer", result.stderr)

    def test_plain_spelling_still_parses(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = str(Path(tmp) / "report.json")
            result = self.run_sampler(
                "--q", "5", "--n", "4", "--k", "2",
                "--pairs-per-family", "1", "--seed", "0", "--out", out,
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(Path(out).is_file())


if __name__ == "__main__":
    unittest.main()
