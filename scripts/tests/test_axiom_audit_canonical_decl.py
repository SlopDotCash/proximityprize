import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit


def run_gate(manifest_text, output):
    with tempfile.TemporaryDirectory() as folder:
        manifest = Path(folder) / "flagships.txt"
        manifest.write_text(manifest_text, encoding="utf-8")
        result = subprocess.CompletedProcess([], 0, output, "")
        err = io.StringIO()
        with patch.object(axiom_audit, "MANIFEST", manifest), \
                patch.object(axiom_audit.subprocess, "run", return_value=result), \
                patch.object(axiom_audit.sys, "argv", ["axiom_audit.py"]), \
                contextlib.redirect_stdout(io.StringIO()), \
                contextlib.redirect_stderr(err):
            return axiom_audit.main(), err.getvalue()


class CanonicalDeclTest(unittest.TestCase):
    def test_redundantly_quoted_decl_matches_lean_report(self):
        code, err = run_gate(
            "ArkLib.Foo «ProximityGap».«flagship»\n",
            "'ProximityGap.flagship' depends on axioms: [propext]\n")
        self.assertEqual(code, 0, err)

    def test_root_qualified_decl_matches_lean_report(self):
        code, err = run_gate(
            "ArkLib.Foo _root_.ProximityGap.flagship\n",
            "'ProximityGap.flagship' does not depend on any axioms\n")
        self.assertEqual(code, 0, err)

    def test_canonical_decl_still_reports_forbidden_axiom(self):
        code, err = run_gate(
            "ArkLib.Foo «ProximityGap».flagship\n",
            "'ProximityGap.flagship' depends on axioms: [sorryAx]\n")
        self.assertEqual(code, 1)
        self.assertIn("forbidden axioms ['sorryAx']", err)

    def test_different_decl_still_has_no_report(self):
        code, err = run_gate(
            "ArkLib.Foo «ProximityGap».flagship\n",
            "'ProximityGap.other' depends on axioms: [propext]\n")
        self.assertEqual(code, 1)
        self.assertIn("no axiom report produced", err)


if __name__ == "__main__":
    unittest.main()
