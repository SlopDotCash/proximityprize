"""Declarations behind an attribute-in prefix reach the catalog."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as extract


def decls_for(source):
    with tempfile.NamedTemporaryFile(
            "w", suffix=".lean", delete=False, encoding="utf-8") as handle:
        handle.write(source)
        path = Path(handle.name)
    try:
        return extract.parse_file(path)
    finally:
        path.unlink()


class AttributeInTests(unittest.TestCase):
    def test_attribute_in_declaration_is_catalogued(self):
        decls = decls_for(
            "attribute [simp] foo in theorem bar : True := trivial\n")
        self.assertEqual([(d["kind"], d["name"]) for d in decls],
                         [("theorem", "bar")])

    def test_chained_prefix_and_modifier_are_catalogued(self):
        decls = decls_for(
            "open Foo in attribute [simp] foo in private theorem bar : True := trivial\n")
        self.assertEqual([d["name"] for d in decls], ["bar"])

    def test_standalone_attribute_adds_no_declaration(self):
        self.assertEqual(decls_for("attribute [simp] foo\n"), [])
        decls = decls_for("theorem bar : True := trivial\n")
        self.assertEqual([d["name"] for d in decls], ["bar"])


if __name__ == "__main__":
    unittest.main()
