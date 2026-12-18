"""Refuse abbreviated arguments to scripts/kb/review_context.py."""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/review_context.py"


class ReviewContextArguments(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT,
        )

    def test_abbreviated_options_refused(self):
        # --ke/--fi/--cit/--ref/--fo must not be silently accepted as
        # --keys/--files/--citations-json/--references-json/--format
        # (argparse's default allow_abbrev=True): the resolver would
        # read generated JSON the caller never spelled in full, or
        # emit the review format for a mistyped flag.
        for args in (("--ke", "somekey"), ("--fi", "ArkLib/Foo.lean"),
                     ("--cit", "citations.json"),
                     ("--ref", "references.json"),
                     ("--fo", "review")):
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
                self.assertIn("--keys", result.stdout)
                self.assertIn("--format", result.stdout)


if __name__ == "__main__":
    unittest.main()
