"""Refuse abbreviated arguments to scripts/kb/sync_from_bib.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/sync_from_bib.py"


class SyncFromBibArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_bib_and_output_refused(self):
        # --b/--bi and --o/--out must not be silently accepted as
        # --bib/--output (argparse's default allow_abbrev=True):
        # the export would read or overwrite a file the caller
        # never spelled in full.
        for args in (("--b", "refs.bib"), ("--bi", "refs.bib"),
                     ("--o", "references.json"),
                     ("--out", "references.json")):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("usage:", result.stdout)
                self.assertIn("--bib", result.stdout)
                self.assertIn("--output", result.stdout)


if __name__ == "__main__":
    unittest.main()
