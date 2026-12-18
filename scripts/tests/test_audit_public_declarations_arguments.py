"""Refuse abbreviated arguments to scripts/integration/audit_public_declarations.py."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/audit_public_declarations.py"


class AuditPublicDeclarationsArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_output_and_limit_refused(self):
        # --out/--lim must not be silently accepted as
        # --output/--limit (argparse's default allow_abbrev=True).
        cases = [
            ("--o", "report.json"), ("--out", "report.json"),
            ("--l", "5"), ("--lim", "5"),
        ]
        for args in cases:
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_abbreviated_output_writes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            report = Path(tmp) / "report.json"
            result = self.run_script("--out", str(report))
            self.assertEqual(result.returncode, 2)
            self.assertFalse(report.exists())

    def test_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)
                self.assertIn("--output", result.stdout)
                self.assertIn("--limit", result.stdout)


if __name__ == "__main__":
    unittest.main()
