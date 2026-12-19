"""Sorry/axiom reports after a bare CR or a line-start BOM must be audited.

Captured build output can separate lines with a bare carriage return (a
progress line overwritten in place), and a redirected log can carry a UTF-8
BOM at a line start. Both audit patterns anchored only at a newline, so
``progress\rwarning: declaration uses 'sorry'`` and a BOM-prefixed axiom
report naming ``sorryAx`` matched neither pattern and passed unaudited.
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


class CarriageReturnReports(unittest.TestCase):
    def test_sorry_warning_after_cr_fails(self):
        code, out, _ = run_audit(
            "building\rwarning: declaration uses 'sorry'\n")
        self.assertEqual(code, 1)
        self.assertIn("warning: declaration uses 'sorry'", out)

    def test_axiom_report_after_cr_is_audited(self):
        code, out, _ = run_audit(
            "building\r'foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("Unapproved axiom(s): sorryAx", out)

    def test_clean_report_after_cr_passes(self):
        code, _, _ = run_audit(
            "building\r'foo' depends on axioms: [propext, Quot.sound]\n")
        self.assertEqual(code, 0)


class BomReports(unittest.TestCase):
    def test_sorry_warning_after_bom_fails(self):
        code, _, _ = run_audit(
            "\ufeffwarning: declaration uses 'sorry'\n")
        self.assertEqual(code, 1)

    def test_axiom_report_after_bom_is_audited(self):
        code, out, _ = run_audit(
            "\ufeffinfo: 'foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("Unapproved axiom(s): sorryAx", out)

    def test_clean_report_after_cr_and_bom_passes(self):
        code, _, _ = run_audit(
            "building\r\ufeff'foo' depends on axioms: [Classical.choice]\n")
        self.assertEqual(code, 0)

    def test_bom_inside_axiom_name_still_fails(self):
        # Only a line-start BOM is skipped; one glued to an axiom name is
        # part of that (unapproved) name, not an encoding artifact.
        code, _, _ = run_audit(
            "'foo' depends on axioms: [propext\ufeff]\n")
        self.assertEqual(code, 2)


if __name__ == "__main__":
    unittest.main()
