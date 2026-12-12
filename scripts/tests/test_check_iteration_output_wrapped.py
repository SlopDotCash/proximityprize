"""Wrapped axiom reports must not slip past check-iteration-output.

Lean wraps long `#print axioms` output: the report can break after the
declaration name or after `depends on axioms:` before the `[`.  The start
regex required `'name' depends on axioms: [` on one line, so a wrapped
report was not recognised at all and an unapproved axiom (sorryAx) in it
passed with exit 0.  The same wrapping applies to the sorry warning.
"""

from pathlib import Path
import subprocess
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "check-iteration-output.py"


def run(output: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(SCRIPT)], input=output,
        capture_output=True, text=True, timeout=30)


class WrappedReportTest(unittest.TestCase):
    def test_wrapped_axiom_reports_are_audited(self):
        for output in (
            "'Foo.bar' depends on axioms:\n [sorryAx]\n",
            "'Foo.bar'\n depends on axioms: [sorryAx]\n",
            "Foo.lean:1:0: info: 'Foo.bar' depends\n on axioms: [sorryAx]\n",
            "'Foo.bar' depends on axioms: [sorryAx]\n",
        ):
            with self.subTest(output=output):
                proc = run(output)
                self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                self.assertIn("sorryAx", proc.stdout)

    def test_wrapped_clean_report_passes(self):
        proc = run("'Foo.bar' depends on axioms:\n [propext, Quot.sound]\n")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_wrapped_sorry_warning_is_caught(self):
        proc = run("Foo.lean:1:0: warning: declaration uses\n `sorry`\n")
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
