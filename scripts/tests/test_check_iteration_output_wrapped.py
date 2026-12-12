"""Wrapped/indented Lean output must not escape the iteration axiom audit.

The audit required single spaces between the words of an axiom report (and
of the sorry warning) and no indentation, so a report wrapped by Lean's
pretty-printer -- ``'brick'`` at the end of one line, ``depends on axioms:
[cheat]`` on the next -- matched nothing and the audit exited 0.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).parents[1] / "check-iteration-output.py"


def run_audit(output: str) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(SCRIPT)], input=output,
        capture_output=True, text=True, timeout=30)


class WrappedIterationOutputTests(unittest.TestCase):
    def test_wrapped_axiom_report_is_rejected(self):
        for output in (
            "'brick'\ndepends on axioms: [cheat]\n",
            "'brick' depends on axioms:\n[cheat]\n",
            "'brick'\tdepends  on\taxioms:  [cheat]\n",
            "  'brick' depends on axioms: [cheat]\n",
            "Foo.lean:1:0: info:\n'brick' depends on axioms: [cheat]\n",
        ):
            with self.subTest(output=output):
                result = run_audit(output)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("cheat", result.stdout)

    def test_wrapped_sorry_warning_is_rejected(self):
        result = run_audit(
            "Foo.lean:1:1: warning: declaration uses\n'sorry'\n")
        self.assertEqual(result.returncode, 1, result.stdout)
        self.assertIn("sorry", result.stdout)

    def test_wrapped_standard_axiom_report_still_passes(self):
        for output in (
            "'brick'\ndepends on axioms: [propext, Classical.choice,\n"
            "  Quot.sound]\n",
            "  'brick' depends on axioms: [propext]\n",
            "'brick' does not depend on any axioms\n",
        ):
            with self.subTest(output=output):
                result = run_audit(output)
                self.assertEqual(result.returncode, 0, result.stdout)


class WrappedReportTest(unittest.TestCase):
    def test_wrapped_axiom_reports_are_audited(self):
        for output in (
            "'Foo.bar' depends on axioms:\n [sorryAx]\n",
            "'Foo.bar'\n depends on axioms: [sorryAx]\n",
            "Foo.lean:1:0: info: 'Foo.bar' depends\n on axioms: [sorryAx]\n",
            "'Foo.bar' depends on axioms: [sorryAx]\n",
        ):
            with self.subTest(output=output):
                proc = run_audit(output)
                self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
                self.assertIn("sorryAx", proc.stdout)

    def test_wrapped_clean_report_passes(self):
        proc = run_audit("'Foo.bar' depends on axioms:\n [propext, Quot.sound]\n")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    def test_wrapped_sorry_warning_is_caught(self):
        proc = run_audit("Foo.lean:1:0: warning: declaration uses\n `sorry`\n")
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
