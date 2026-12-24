"""A flagship declaration pinned twice is a manifest error.

The residual manifest already refuses a pin written twice
(``forbidden_tokens.load_manifest``), but the flagship manifest had
no such check: a duplicated line generated ``#print axioms`` twice,
reported the declaration OK twice and inflated the audited count --
hiding that the second line was meant to pin a different declaration
that then went unaudited.
"""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import axiom_audit


class AxiomAuditDuplicateFlagshipTests(unittest.TestCase):
    def run_main(self, manifest_text, argv):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            manifest = root / "flagship_axioms.txt"
            manifest.write_text(manifest_text, encoding="utf-8")
            stdout, stderr = io.StringIO(), io.StringIO()
            with patch.object(axiom_audit, "MANIFEST", manifest), \
                    patch.object(axiom_audit, "RESIDUALS",
                                 root / "residual_axioms.txt"), \
                    patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(stdout), \
                    contextlib.redirect_stderr(stderr):
                result = axiom_audit.main()
            return result, stdout.getvalue(), stderr.getvalue()

    def test_duplicate_declaration_is_refused_with_both_lines(self):
        result, _stdout, stderr = self.run_main(
            "ArkLib.A Ns.foo\nArkLib.B Ns.foo\n", ["axiom_audit.py"])
        self.assertEqual(result, 1)
        self.assertIn("duplicate flagship declaration Ns.foo", stderr)
        self.assertIn("lines 1 and 2", stderr)

    def test_quoted_spelling_of_the_same_declaration_is_a_duplicate(self):
        result, _stdout, stderr = self.run_main(
            "ArkLib.A Ns.foo\nArkLib.A Ns.«foo»\n", ["axiom_audit.py"])
        self.assertEqual(result, 1)
        self.assertIn("duplicate flagship declaration", stderr)

    def test_distinct_declarations_still_list_modules(self):
        result, stdout, _stderr = self.run_main(
            "ArkLib.A Ns.foo\nArkLib.B Ns.bar\n",
            ["axiom_audit.py", "--print-modules"])
        self.assertEqual(result, 0)
        self.assertEqual(stdout.split(), ["ArkLib.A", "ArkLib.B"])


if __name__ == "__main__":
    unittest.main()
