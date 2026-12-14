"""Unknown long options must not be linted as filenames.

``--fix`` is lint-style's only option, but any other ``--...``
argument (a mistyped ``--fixx``, or ``--help``) was passed to
``lint()`` as a path, so the run crashed opening a file that does
not exist and exited 3 -- the code reserved for a linter crash --
instead of refusing the argument with the usage exit.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
LINT = SCRIPTS / "lint-style.py"


def run_lint(*args):
    return subprocess.run(
        [sys.executable, str(LINT), *args],
        capture_output=True, text=True)


class UnknownArgumentTests(unittest.TestCase):
    def test_unknown_options_are_refused(self):
        for args in (("--help",), ("--fixx", "ArkLib.lean"),
                     ("--fix", "--bogus", "ArkLib.lean")):
            with self.subTest(args=args):
                result = run_lint(*args)
                self.assertEqual(result.returncode, 2)
                self.assertIn("unknown argument", result.stderr)

    def test_no_files_still_refuses(self):
        result = run_lint("--fix")
        self.assertEqual(result.returncode, 2)
        self.assertIn("Usage:", result.stderr)


if __name__ == "__main__":
    unittest.main()
