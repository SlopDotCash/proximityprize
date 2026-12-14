"""Wrapped `#print axioms` reports must still be parsed by the clean-room audit.

Lean wraps long reports, and the break can fall inside `depends on
axioms:` or before the `[` (scripts/axiom_audit.py already joins those
tokens with arbitrary whitespace). The clean-room audit matched only the
single-space spelling, so a wrapped report produced no entry at all and
the audit failed with "no axiom report produced" for a declaration Lean
had reported on -- and a wrapped forbidden axiom was never seen either.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proximity_prize_cleanroom_audit as audit


class WrappedAxiomReportTests(unittest.TestCase):
    def test_wrapped_dependency_report_is_parsed(self):
        for output in (
            "'candidate' depends on\n axioms: [propext, sorryAx]\n",
            "'candidate'\n depends on axioms:\n [propext, sorryAx]\n",
            "'candidate' depends\n on axioms : [propext]\n",
        ):
            with self.subTest(output=output):
                reported = audit.parse_axioms(output)
                self.assertIn("candidate", reported)
                self.assertIn("propext", reported["candidate"])
        # The forbidden axiom in a wrapped report is retained, not dropped.
        reported = audit.parse_axioms(
            "'candidate' depends on\n axioms: [propext, sorryAx]\n")
        self.assertEqual(reported["candidate"], {"propext", "sorryAx"})

    def test_wrapped_no_dependency_report_is_parsed(self):
        reported = audit.parse_axioms(
            "'candidate' does not\n depend on any axioms\n")
        self.assertEqual(reported, {"candidate": set()})

    def test_unwrapped_reports_still_parse(self):
        self.assertEqual(
            audit.parse_axioms("'candidate' depends on axioms: [propext]\n"),
            {"candidate": {"propext"}},
        )
        self.assertEqual(
            audit.parse_axioms("'candidate' does not depend on any axioms\n"),
            {"candidate": set()},
        )

    def test_wrapped_report_still_terminates_the_signature(self):
        entry = audit.Entry("active", "Init", "candidate", "mcaPrize", (), 1)
        output = (
            "candidate : mcaPrize 0\n"
            "'candidate' does not\n depend on any axioms\n"
        )
        self.assertEqual(audit.check_signature(entry, output), [])


if __name__ == "__main__":
    unittest.main()
