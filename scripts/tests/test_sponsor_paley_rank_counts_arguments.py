"""Sponsor Paley rank counts verifier argument validation.

The verifier built its ArgumentParser without allow_abbrev=False, so
argparse silently accepted unambiguous abbreviations of its only long
option: ``--r first second`` and ``--rec first second`` ran as
``--receipts first second``, and ``--h`` printed help. A truncated or
mistyped flag therefore ran the documented reproduction check in
docs/research/proximity-gap/paley-production-rank-counts.md under a
spelling the document never uses, instead of reporting a usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/check_sponsor_paley_rank_counts.py"


class SponsorPaleyRankCountsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def test_abbreviated_arguments_refused(self):
        for args in [("rank-bin", "--r", "first", "second"),
                     ("rank-bin", "--re", "first", "second"),
                     ("rank-bin", "--rec", "first", "second"),
                     ("rank-bin", "--receipt", "first", "second"),
                     ("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, '')
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--receipts", result.stdout)
                self.assertIn("rank_bin", result.stdout)


if __name__ == "__main__":
    unittest.main()
