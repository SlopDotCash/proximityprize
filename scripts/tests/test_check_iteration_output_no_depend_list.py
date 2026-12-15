#!/usr/bin/env python3
"""A no-axioms claim that lists axioms must fail closed.

Lean's empty report is ``'name' does not depend on any axioms`` with
no list.  The same claim carrying a list (``... any axioms:
[sorryAx]``) contains no ``depends on axioms``, so it matched neither
the well-formed report pattern nor the malformed-report guard and the
listed axioms passed the audit unaudited.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-iteration-output.py"


def run(output: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, str(SCRIPT)], input=output,
                          capture_output=True, text=True)


class NoDependListTests(unittest.TestCase):
    def test_no_depend_claim_listing_axioms_fails(self):
        for output in (
            "'Foo' does not depend on any axioms: [sorryAx]\n",
            "'Foo' does not depend on any axioms [sorryAx]\n",
            "'Foo' does not depend on axioms: [sorryAx]\n",
            "'foo'' does not depend on any axioms: [sorryAx]\n",
            "'Foo' does\nnot depend on any\naxioms: [sorryAx]\n",
            "'Foo' does not depend on any axioms:\n[sorryAx]\n",
        ):
            with self.subTest(output=output):
                result = run(output)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertIn("malformed", result.stdout)

    def test_plain_no_depend_report_still_passes(self):
        for output in (
            "'Foo' does not depend on any axioms\n",
            "'Foo' does not depend\non any axioms\n",
            "'foo'' does not depend on any axioms\n",
            "'Foo' does not depend on any axioms.\n",
            "'Foo' depends on axioms: [propext]\n"
            "'Bar' does not depend on any axioms\n",
        ):
            with self.subTest(output=output):
                self.assertEqual(run(output).returncode, 0)


if __name__ == "__main__":
    unittest.main()
