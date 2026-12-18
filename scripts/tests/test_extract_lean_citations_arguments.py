"""Refuse abbreviated arguments to extract_lean_citations.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/extract_lean_citations.py"


class ExtractLeanCitationsArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        # --lean/--ref/--out must not be silently accepted as
        # --lean-root/--references-json/--output (argparse's default
        # allow_abbrev=True): a truncated flag would scan/write paths
        # the caller never spelled out.
        for args in (("--lean", "ArkLib"), ("--ref", "x.json"),
                     ("--out", "x.json"), ("--bi", "x.bib")):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--lean-root", result.stdout)


if __name__ == "__main__":
    unittest.main()
