"""Malformed axiom reports for primed declarations must fail closed.

Lean prints `#print axioms foo'` as `'foo'' depends on axioms: [...]`. The
malformed-report guard (`AXIOM_REPORT_LIKE`) once lacked the prime alternative
its well-formed counterpart (`AXIOM_REPORT_START`) has, so a truncated report
for a name ending in a prime matched neither pattern and passed unaudited.
"""
import contextlib
import importlib.util
import io
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "check_iteration_output", SCRIPTS / "check-iteration-output.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class FakeStdin:
    def __init__(self, text):
        self.buffer = io.BytesIO(text.encode("utf-8"))


def run_audit(output):
    out, err = io.StringIO(), io.StringIO()
    with patch.object(sys, "stdin", FakeStdin(output)), \
            contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        return audit.main([]), out.getvalue(), err.getvalue()


class MalformedPrimedReports(unittest.TestCase):
    def test_missing_colon_fails_closed(self):
        code, out, _ = run_audit("'foo'' depends on axioms [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("malformed", out)

    def test_truncated_after_colon_fails_closed(self):
        code, out, _ = run_audit("'foo'' depends on axioms:")
        self.assertEqual(code, 2)
        self.assertIn("malformed", out)

    def test_colon_without_bracket_fails_closed(self):
        code, out, _ = run_audit("'foo'' depends on axioms: sorryAx\n")
        self.assertEqual(code, 2)
        self.assertIn("malformed", out)

    def test_double_primed_missing_colon_fails_closed(self):
        code, out, _ = run_audit("'foo''' depends on axioms [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("malformed", out)


class WellFormedPrimedReports(unittest.TestCase):
    def test_clean_primed_report_passes(self):
        code, _, _ = run_audit(
            "'foo'' depends on axioms: [propext, Classical.choice]\n")
        self.assertEqual(code, 0)

    def test_primed_sorryax_is_unapproved(self):
        code, out, _ = run_audit("'foo'' depends on axioms: [propext, sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("Unapproved axiom(s): sorryAx", out)


class UnprimedControls(unittest.TestCase):
    def test_unprimed_missing_colon_fails_closed(self):
        code, out, _ = run_audit("'foo' depends on axioms [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("malformed", out)

    def test_guillemet_clean_report_passes(self):
        code, _, _ = run_audit("'Foo.«a b»' depends on axioms: [Quot.sound]\n")
        self.assertEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
