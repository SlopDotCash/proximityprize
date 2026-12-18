"""Refuse duplicate/abbreviated options in scripts/kb/lint.py.

Plain argparse ``store`` is last-wins, so a repeated scalar option
silently re-aimed the lint at the second path and dropped the first,
a repeated flag was silently accepted, and an abbreviated spelling
such as ``--bi`` was accepted as ``--bib``.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/lint.py"

class KbLintDuplicateOptions(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              capture_output=True, text=True, timeout=120, cwd=ROOT)
    def test_duplicate_scalar_refused(self):
        for args in (("--bib", "a.bib", "--bib", "b.bib"),
                     ("--references-json", "a.json", "--references-json", "b.json"),
                     ("--citations-json", "a.json", "--citations-json", "b.json")):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)
    def test_duplicate_flag_refused(self):
        for args in (("--strict-cited-pages", "--strict-cited-pages"),
                     ("--use-generated-indexes", "--use-generated-indexes")):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)
    def test_abbreviated_refused(self):
        result = self.run_script("--bi", "a.bib")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--bib", result.stdout)

if __name__ == "__main__":
    unittest.main()
