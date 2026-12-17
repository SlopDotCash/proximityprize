#!/usr/bin/env python3
"""The MCA sampler must refuse abbreviated option spellings.

argparse accepts any unambiguous prefix by default, so a truncated
``--pairs`` or ``--o`` silently ran the sampler and wrote its report
instead of refusing the mistyped command line.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/proximity_prize_mca_sampler.py"
BASE = ["--q", "5", "--n", "4", "--k", "1"]


class McaSamplerAbbrevArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_options_refused_before_sampling(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "report.json"
            for abbreviated in (
                ["--pairs", "1", "--out", str(out)],
                ["--pairs-per-family", "1", "--o", str(out)],
                ["--pairs-per-family", "1", "--se", "0", "--out", str(out)],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_probe(*BASE, *abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertNotIn("eps_mca", result.stdout)
                    self.assertFalse(out.exists())

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "report.json"
            result = self.run_probe(
                *BASE, "--pairs-per-family", "1", "--seed", "0",
                "--out", str(out))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue(out.is_file())


if __name__ == "__main__":
    unittest.main()
