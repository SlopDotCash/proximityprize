"""Abbreviated long options must not run the changed-module audit.

``argparse`` accepts any unambiguous prefix of a long option by
default, so ``--job 2``, ``--ax`` and ``--la DIR`` ran the audit (the
second with its axiom sweep) exactly as if ``--jobs``, ``--axioms``
and ``--lake`` had been spelled out, and ``--h`` printed help with a
success exit. A truncated command line must be refused instead.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
AUDIT = SCRIPTS / "audit-changed-modules.py"


def run_audit(*args):
    return subprocess.run(
        [sys.executable, str(AUDIT), *args],
        capture_output=True, text=True)


class AbbreviatedArgumentTests(unittest.TestCase):
    def test_abbreviated_options_are_refused(self):
        for args in (("base", "--job", "2"), ("base", "--ax"),
                     ("base", "--la", "somewhere"), ("--h",)):
            with self.subTest(args=args):
                result = run_audit(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("unrecognized arguments", result.stderr)

    def test_exact_help_still_works(self):
        result = run_audit("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("--jobs", result.stdout)
        self.assertIn("--axioms", result.stdout)


if __name__ == "__main__":
    unittest.main()
