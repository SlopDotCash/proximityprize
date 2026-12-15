"""Reports after a carriage return must not pass the iteration audit.

Progress output overwrites its line with a bare ``\\r``, so a report or
warning printed after it is not at the start of a ``\\n``-delimited line.
The line-anchored patterns matched neither the well-formed report nor the
malformed-report guard, so ``building\\r'foo' depends on axioms: [sorryAx]``
passed unaudited and a sorry warning after a carriage return was invisible.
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


class CarriageReturnTests(unittest.TestCase):
    def test_axiom_report_after_carriage_return_is_audited(self):
        code, out, _ = run_audit(
            "building Foo\r'foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("Unapproved axiom(s): sorryAx", out)

    def test_sorry_warning_after_carriage_return_fails(self):
        code, _, _ = run_audit(
            "building Foo\rwarning: declaration uses 'sorry'\n")
        self.assertEqual(code, 1)

    def test_clean_report_after_carriage_return_passes(self):
        code, _, _ = run_audit(
            "building Foo\r'foo' depends on axioms: "
            "[propext, Classical.choice]\n")
        self.assertEqual(code, 0)

    def test_crlf_report_is_audited(self):
        code, out, _ = run_audit(
            "'foo' depends on axioms: [sorryAx]\r\n")
        self.assertEqual(code, 2)
        self.assertIn("Unapproved axiom(s): sorryAx", out)


if __name__ == "__main__":
    unittest.main()
