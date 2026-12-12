"""A wrapped #print axioms report must still be read by the axiom audit.

Lean's pretty-printer wraps long messages, so the break can fall inside
"depends on axioms:" or before the "[" -- the same wrapping
check-iteration-output.py already handles. DEP_RE/NODEP_RE required the
whole "'name' depends on axioms: [" on one line with single spaces, so a
wrapped report matched nothing and the audit failed the declaration as
"no axiom report produced" even though Lean printed one (and a wrapped
no-dependency line likewise).
"""
import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import axiom_audit


class WrappedReportTest(unittest.TestCase):
    def test_wrapped_dependency_report(self):
        out = ("'ArkLib.veryLongFlagshipName' depends on\n"
               "  axioms: [propext, sorryAx]\n")
        match = axiom_audit.DEP_RE.search(out)
        self.assertIsNotNone(match)
        self.assertEqual(match.group(1), "ArkLib.veryLongFlagshipName")
        self.assertEqual(
            axiom_audit.split_axiom_list(match.group(2)),
            {"propext", "sorryAx"})

    def test_report_wrapped_before_the_bracket(self):
        out = "'foo' depends on axioms:\n  [Classical.choice]\n"
        match = axiom_audit.DEP_RE.search(out)
        self.assertIsNotNone(match)
        self.assertEqual(match.group(1), "foo")

    def test_wrapped_no_dependency_report(self):
        out = "'foo' does not depend on any\n  axioms\n"
        match = axiom_audit.NODEP_RE.search(out)
        self.assertIsNotNone(match)
        self.assertEqual(match.group(1), "foo")

    def test_unwrapped_reports_still_match(self):
        self.assertIsNotNone(axiom_audit.DEP_RE.search(
            "'foo'' depends on axioms: [propext]"))
        self.assertIsNotNone(axiom_audit.NODEP_RE.search(
            "'foo' does not depend on any axioms"))


if __name__ == "__main__":
    unittest.main()
