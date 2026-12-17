"""Stray arguments to the iteration-output audit must fail closed.

The audit reads stdin only and never looked at argv, so
``check-iteration-output.py build.log`` silently audited stdin instead:
with empty stdin it exited 0 while the named log -- unapproved axioms
included -- went unchecked.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-iteration-output.py"


def run(args, output=""):
    return subprocess.run([sys.executable, str(SCRIPT), *args], input=output,
                          capture_output=True, text=True)


class StrayArgumentTests(unittest.TestCase):
    def test_filename_argument_refused_despite_empty_stdin(self):
        result = run(["build.log"])
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("Usage:", result.stderr)

    def test_help_and_flag_arguments_refused(self):
        for args in (["--help"], ["--dry-run"], ["-"]):
            with self.subTest(args=args):
                result = run(args, "'Foo' depends on axioms: [sorryAx]\n")
                self.assertEqual(result.returncode, 2,
                                 result.stdout + result.stderr)
                self.assertIn("Usage:", result.stderr)

    def test_no_arguments_still_audits_stdin(self):
        self.assertEqual(
            run([], "'Foo' depends on axioms: [propext]\n").returncode, 0)
        self.assertEqual(
            run([], "'Foo' depends on axioms: [sorryAx]\n").returncode, 2)


if __name__ == "__main__":
    unittest.main()
