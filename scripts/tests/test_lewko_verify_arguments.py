"""Argument spelling for the Lewko verifier.

The parser accepted undocumented prefixes of its long options, so
``--sou <clone>`` silently ran the verifier against that source and
``--hel`` printed help, even though only ``--source`` and ``--help``
are documented.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
VERIFY = ROOT / "scripts/integration/lewko/verify.py"


class LewkoVerifyArguments(unittest.TestCase):
    def run_verify(self, *args):
        return subprocess.run(
            [sys.executable, str(VERIFY), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def test_abbreviated_long_options_refused(self):
        for args in [("--sou", "example"), ("--so", "example"),
                     ("--s", "example"), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_verify(*args)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        result = self.run_verify("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--source", result.stdout)


if __name__ == "__main__":
    unittest.main()
