#!/usr/bin/env python3
"""CLI argument spelling for the public declaration audit.

argparse's default prefix matching silently accepted shortened long
options: ``--out report.json`` meant ``--output report.json`` and
``--lim 5`` meant ``--limit 5``, so a mistyped flag quietly wrote the
report to a file (or bounded it) instead of being refused. Only the
documented spellings should parse.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/audit_public_declarations.py"


def run(*args):
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        capture_output=True, text=True, timeout=60, cwd=ROOT,
    )


class AuditPublicDeclarationsAbbrevTests(unittest.TestCase):
    def test_abbreviated_options_are_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / "report.json"
            for args in (("--out", str(target)), ("--o", str(target)),
                         ("--lim", "5"), ("--l", "5")):
                with self.subTest(args=args):
                    result = run(*args)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertIn("unrecognized arguments", result.stderr)
            self.assertFalse(target.exists())

    def test_documented_spelling_still_parses(self):
        result = run("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--output", result.stdout)
        self.assertIn("--limit", result.stdout)


if __name__ == "__main__":
    unittest.main()
