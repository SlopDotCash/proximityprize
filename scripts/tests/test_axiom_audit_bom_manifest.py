"""A BOM-prefixed flagship manifest reads as the same manifest.

An editor saving scripts/flagship_axioms.txt with a UTF-8 BOM must
not prefix the first module name: the audit would generate an
import of a module that does not exist and fail as a compile
error instead of auditing the pinned declarations.
"""

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import axiom_audit  # noqa: E402


class TestBomManifest(unittest.TestCase):
    def print_modules(self, manifest_bytes):
        with tempfile.TemporaryDirectory() as tmp:
            manifest = Path(tmp) / "flagship_axioms.txt"
            manifest.write_bytes(manifest_bytes)
            out = io.StringIO()
            with mock.patch.object(axiom_audit, "MANIFEST", manifest), \
                    mock.patch.object(
                        sys, "argv", ["axiom_audit.py", "--print-modules"]), \
                    contextlib.redirect_stdout(out):
                code = axiom_audit.main()
            return code, out.getvalue()

    def test_bom_before_first_entry(self):
        code, out = self.print_modules(
            b"\xef\xbb\xbfArkLib.Example ArkLib.Example.flagship\n")
        self.assertEqual(code, 0)
        self.assertIn("ArkLib.Example\n", out)
        self.assertNotIn("\ufeff", out)

    def test_bom_before_first_comment(self):
        code, out = self.print_modules(
            b"\xef\xbb\xbf# pinned\n"
            b"ArkLib.Example ArkLib.Example.flagship\n")
        self.assertEqual(code, 0)
        self.assertIn("ArkLib.Example\n", out)


if __name__ == "__main__":
    unittest.main()
