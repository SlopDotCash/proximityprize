#!/usr/bin/env python3
"""Malformed axiom reports must fail closed, not be silently skipped.

Only a well-formed `'name' depends on axioms: [...]` was audited; a report
missing its brackets or colon (`depends on axioms: sorryAx`) matched
nothing and passed with exit 0, and empty list entries (`[propext,,]`)
were silently dropped. A truncated/mangled report is exactly where an
unapproved axiom would hide.
"""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "check-iteration-output.py"


def run(output: str) -> subprocess.CompletedProcess:
    return subprocess.run([sys.executable, str(SCRIPT)], input=output,
                          capture_output=True, text=True)


class MalformedReportTests(unittest.TestCase):
    def test_bracketless_report_fails(self):
        result = run("'Foo' depends on axioms: sorryAx\n")
        self.assertEqual(result.returncode, 2, result.stdout)

    def test_missing_colon_report_fails(self):
        result = run("'Foo' depends on axioms [sorryAx]\n")
        self.assertEqual(result.returncode, 2, result.stdout)

    def test_empty_list_entries_fail(self):
        for output in ("'Foo' depends on axioms: [propext,,]\n",
                       "'Foo' depends on axioms: [, propext]\n",
                       "'Foo' depends on axioms: [propext, ]\n"):
            with self.subTest(output=output):
                self.assertEqual(run(output).returncode, 2)

    def test_wrapped_malformed_reports_fail(self):
        for output in ("'Foo'\ndepends on axioms [sorryAx]\n",
                       "'Foo'\n\tdepends on axioms [sorryAx]\n",
                       "'Foo'\ndepends on axioms: sorryAx\n"):
            with self.subTest(output=output):
                self.assertEqual(run(output).returncode, 2)

    def test_wrapped_well_formed_report_still_passes(self):
        self.assertEqual(run("'Foo'\ndepends on axioms: [propext]\n").returncode, 0)

    def test_well_formed_reports_still_pass(self):
        self.assertEqual(
            run("'Foo' depends on axioms: [propext, Classical.choice]\n"
                "'Bar' depends on axioms: []\n"
                "'Baz' does not depend on any axioms\n").returncode, 0)


if __name__ == "__main__":
    unittest.main()
