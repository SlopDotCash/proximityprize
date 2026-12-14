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


class ColouredAndIndentedOutputTests(unittest.TestCase):
    def test_ansi_coloured_sorry_warning_fails(self):
        code, out, _ = run_audit(
            "\x1b[33mwarning\x1b[0m: declaration uses 'sorry'\n")
        self.assertEqual(code, 1)
        self.assertIn("warning: declaration uses 'sorry'", out)

    def test_ansi_coloured_axiom_report_is_audited(self):
        code, out, _ = run_audit(
            "\x1b[36minfo\x1b[0m: 'foo' depends on axioms: [sorryAx]\n")
        self.assertEqual(code, 2)
        self.assertIn("Unapproved axiom(s): sorryAx", out)

    def test_indented_sorry_warning_fails(self):
        code, _, _ = run_audit("  warning: declaration uses 'sorry'\n")
        self.assertEqual(code, 1)

    def test_ansi_coloured_clean_report_passes(self):
        code, _, _ = run_audit(
            "\x1b[36minfo\x1b[0m: 'foo' depends on axioms: "
            "[propext, Classical.choice]\n")
        self.assertEqual(code, 0)


if __name__ == "__main__":
    unittest.main()
