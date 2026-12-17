"""A quoted name may sit directly against its declaration keyword.

Lean accepts ``def«foo»``, ``namespace«Foo»``, ``section«S»`` and
``end«Foo»`` (the escaped component is its own token), but the catalog
patterns required whitespace before the name: a glued declaration was
catalogued as anonymous and a glued namespace never opened its scope,
so everything inside it carried the wrong namespace.
"""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations


def parse_source(source):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Probe.lean"
        path.write_text(source, encoding="utf-8")
        return extract_declarations.parse_file(path)


class GluedQuotedNameTests(unittest.TestCase):
    def test_glued_declaration_and_namespace(self):
        decls = parse_source(
            "namespace«Foo»\n"
            "def«bar» : Nat := 1\n"
            "theorem«baz» : True := trivial\n"
            "end«Foo»\n"
            "def qux : Nat := 2\n"
        )
        self.assertEqual(
            [(d["name"], d["namespace"]) for d in decls],
            [("Foo.bar", "Foo"), ("Foo.baz", "Foo"), ("qux", "")],
        )

    def test_glued_section(self):
        decls = parse_source(
            "section«S»\n"
            "def bar : Nat := 1\n"
            "end«S»\n"
            "def baz : Nat := 2\n"
        )
        self.assertEqual([d["name"] for d in decls], ["bar", "baz"])

    def test_plain_identifier_is_not_split(self):
        decls = parse_source("def foo : Nat := 1\n")
        self.assertEqual([d["name"] for d in decls], ["foo"])


if __name__ == "__main__":
    unittest.main()
