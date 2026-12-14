"""Refuse abbreviated arguments to sorry_census.py."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/sorry_census.py"


class SorryCensusArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_flags_refused(self):
        # --f/--fail/--fail-on must not be silently accepted as
        # --fail-on-holes, nor --o/--r/--ba as --out/--root/--baseline
        # (argparse's default allow_abbrev=True).
        cases = [
            ("--f",), ("--fail",), ("--fail-on",), ("--fail-on-hole",),
            ("--o", "report.json"), ("--r", "."), ("--ba", "base.json"),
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

    def test_full_spellings_and_help_still_work(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "ArkLib").mkdir()
            report = root / "report.json"
            result = self.run_script(
                "--root", str(root),
                "--baseline", str(root / "missing.json"),
                "--out", str(report),
                "--fail-on-holes",
            )
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertTrue(report.is_file())
            self.assertIn('"total_tokens": 0', result.stdout)
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)
                self.assertIn("--fail-on-holes", result.stdout)


if __name__ == "__main__":
    unittest.main()
