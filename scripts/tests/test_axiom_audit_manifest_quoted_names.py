"""Flagship manifest entries whose quoted name contains a space must parse.

Lean declaration names may use a guillemet-quoted component with spaces
(e.g. `ProximityGap.«flagship bound»`); the axiom-report parser already
accepts that form, so pinning such a declaration in flagship_axioms.txt
must not crash the manifest reader.
"""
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


QUOTED = "ProximityGap.«flagship bound»"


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


class QuotedManifestNames(unittest.TestCase):
    def test_quoted_name_with_space_is_audited(self):
        code, err = run_gate(
            f"ArkLib.Foo {QUOTED}\n",
            f"'{QUOTED}' depends on axioms: [propext, Classical.choice]\n")
        self.assertEqual(code, 0, err)

    def test_quoted_name_with_space_reports_forbidden_axiom(self):
        code, err = run_gate(
            f"ArkLib.Foo {QUOTED}\n",
            f"'{QUOTED}' depends on axioms: [sorryAx]\n")
        self.assertEqual(code, 1)
        self.assertIn(f"{QUOTED}: forbidden axioms ['sorryAx']", err)

    def test_quoted_module_with_space_is_audited(self):
        # The module side can carry a spaced quoted component too
        # (`ArkLib.«Foo Bar»` is the module of `ArkLib/Foo Bar.lean`);
        # splitting on the first space truncated it to `ArkLib.«Foo` and
        # the generated audit file imported a module that does not exist.
        code, err = run_gate(
            f"ArkLib.«Foo Bar» {QUOTED}\n",
            f"'{QUOTED}' depends on axioms: [propext]\n")
        self.assertEqual(code, 0, err)

    def test_malformed_manifest_line_fails_cleanly(self):
        code, err = run_gate("ArkLib.Foo\n", "")
        self.assertEqual(code, 1)
        self.assertIn("malformed manifest line", err)


if __name__ == "__main__":
    unittest.main()
