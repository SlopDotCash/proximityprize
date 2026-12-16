"""MCA sampler integer options read plain decimal digits only."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/proximity_prize_mca_sampler.py"


class McaSamplerIntSpelling(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT)

    def test_non_plain_spellings_refused_before_sampling(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "report.json"
            for bad in ("1_01", "+101", " 101", "١٠١"):
                with self.subTest(bad=bad):
                    result = self.run_probe(
                        "--q", bad, "--n", "4", "--k", "1",
                        "--pairs-per-family", "1", "--out", str(out))
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertFalse(out.exists())

    def test_plain_spelling_still_runs(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "report.json"
            result = self.run_probe(
                "--q", "5", "--n", "4", "--k", "1",
                "--pairs-per-family", "1", "--seed", "-1",
                "--out", str(out))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue(out.is_file())


if __name__ == "__main__":
    unittest.main()
