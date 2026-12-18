#!/usr/bin/env python3
"""proximity_prize_mca_sampler must refuse duplicate scalar options.

Plain argparse ``store`` is last-wins, so ``--seed 1 --seed 2``
silently sampled with seed 2 while the command line also claimed
seed 1, and a repeated ``--q``/``--n``/``--k``/``--pairs-per-family``/
``--out`` likewise re-aimed the sampled report instead of refusing
the ambiguous command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/proximity_prize_mca_sampler.py"


class McaSamplerDuplicateOptions(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_duplicate_scalar_options_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            cases = [
                ["--q", "101", "--q", "103"],
                ["--n", "12", "--n=13"],
                ["--k", "2", "--k", "3"],
                ["--pairs-per-family", "1", "--pairs-per-family", "2"],
                ["--seed", "1", "--seed", "2"],
                ["--out", str(report), "--out=" + str(Path(tmp) / "o.json")],
            ]
            for args in cases:
                with self.subTest(args=args):
                    result = self.run_script(*args)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertIn("may only be given once", result.stderr)
                    self.assertFalse(report.exists())

    def test_single_spellings_still_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            result = self.run_script(
                "--q", "101", "--n", "12", "--k", "2",
                "--pairs-per-family", "1", "--seed", "0",
                "--out", str(report),
            )
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue(report.is_file())


if __name__ == "__main__":
    unittest.main()
