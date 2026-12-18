"""Refuse duplicate scalar arguments to scripts/kb/sync_from_bib.py.

Plain argparse ``store`` is last-wins, so a repeated ``--bib`` or
``--output`` silently re-aimed the export at the second file and
dropped the first instead of refusing the ambiguous command line.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/sync_from_bib.py"


class SyncFromBibDuplicateOptions(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_duplicate_bib_and_output_refused(self):
        for args in (
            ("--bib", "a.bib", "--bib", "b.bib"),
            ("--output", "a.json", "--output", "b.json"),
            ("--bib", "a.bib", "--output", "a.json", "--bib", "b.bib"),
        ):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("may only be given once", result.stderr)

    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--bib", result.stdout)
        self.assertIn("--output", result.stdout)


if __name__ == "__main__":
    unittest.main()
