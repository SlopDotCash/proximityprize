"""Axiom names with unicode line separators must survive the inventory.

A ``«…»`` quoted name component may contain any character but ``»``,
including ``\\u2028`` and ``\\f``. The inventory command escapes only
backslash/tab/newline/carriage-return, so such a name is printed
verbatim -- and ``str.splitlines()`` in ``check_inventory`` (and in
``forbidden_tokens.load_manifest``) also breaks on those characters,
cutting the inventory row / manifest pin in two: the axiom vanished
behind a malformed-line failure and its pin could not be written at
all. Rows and manifest lines are ``\\n``-terminated (CRLF tolerated),
so both readers split on ``\\n`` only -- the trap inject_nav and
revert_nav already document.
"""
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
import axiom_audit  # noqa: E402
import forbidden_tokens  # noqa: E402

DIGEST = "sha256:" + "0" * 64


def pins(*entries):
    return {fqn: forbidden_tokens.Pin(fqn, path, DIGEST, "#2", 1)
            for fqn, path in entries}


class AxiomInventoryLineSeparatorsTests(unittest.TestCase):
    def test_pinned_axiom_with_line_separator_in_name_passes(self):
        for separator in ("\u2028", "\f", "\x85"):
            name = f"ArkLib.«a{separator}b»"
            with self.subTest(separator=repr(separator)):
                out = f"noise\nAXIOM-INVENTORY\t{name}\tArkLib.Foo\n"
                self.assertEqual(
                    axiom_audit.check_inventory(
                        out, pins((name, "ArkLib/Foo.lean"))),
                    ([], []))

    def test_crlf_inventory_row_still_passes(self):
        out = "AXIOM-INVENTORY\tNs.residual\tArkLib.Foo\r\n"
        self.assertEqual(
            axiom_audit.check_inventory(
                out, pins(("Ns.residual", "ArkLib/Foo.lean"))),
            ([], []))

    def test_manifest_pin_with_line_separator_in_name_loads(self):
        name = "ArkLib.«a\u2028b»"
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "residual_axioms.txt"
            manifest.write_text(
                f"{name}  ArkLib/Foo.lean  {DIGEST}  # note\n",
                encoding="utf-8")
            loaded, errors = forbidden_tokens.load_manifest(manifest)
            self.assertEqual(errors, [])
            self.assertEqual(list(loaded), [name])

    def test_crlf_manifest_still_loads(self):
        with tempfile.TemporaryDirectory() as directory:
            manifest = Path(directory) / "residual_axioms.txt"
            manifest.write_bytes(
                f"Ns.residual  ArkLib/Foo.lean  {DIGEST}\r\n".encode())
            loaded, errors = forbidden_tokens.load_manifest(manifest)
            self.assertEqual(errors, [])
            self.assertEqual(list(loaded), ["Ns.residual"])


if __name__ == "__main__":
    unittest.main()
