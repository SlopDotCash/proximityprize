"""Refuse abbreviated arguments to residual_census.py."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/residual_census.py"


class ResidualCensusArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_flags_refused(self):
        # --r/--o/--wiki-o must not be silently accepted as
        # --root/--out/--wiki-out (argparse's default allow_abbrev=True).
        cases = [
            ("--r", "."), ("--o", "report.json"),
            ("--wiki-o", "ledger.md"), ("--hel",),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_abbreviated_out_writes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            result = self.run_script("--o", str(report))
            self.assertEqual(result.returncode, 2)
            self.assertFalse(report.exists())

    def test_full_spelling_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)
                self.assertIn("--wiki-out", result.stdout)


if __name__ == "__main__":
    unittest.main()
