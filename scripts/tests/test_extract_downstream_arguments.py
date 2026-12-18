"""Refuse abbreviated arguments to extract_downstream_extensions.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/extract_downstream_extensions.py"


class ExtractDownstreamArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        # --prune/--down/--out/--self must not be silently accepted as
        # --prune-exact/--downstream-ref/--output-dir/--self-test
        # (argparse's default allow_abbrev=True). --prune-exact edits
        # current source, so an abbreviation must never trigger it.
        for args in (("--prune",), ("--down", "abc"), ("--out", "x"),
                     ("--self",), ("--map", "x.json"), ("--up", "abc")):
            with self.subTest(args=args):
                result = self.run_script(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        for flag in ("--help", "-h"):
            with self.subTest(flag=flag):
                result = self.run_script(flag)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--prune-exact", result.stdout)


if __name__ == "__main__":
    unittest.main()
