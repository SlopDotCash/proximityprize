"""Quoted and Unicode scope names must move the namespace stack.

Declaration names already accept guillemet-quoted and Unicode-letter
components, but the `namespace`/`section`/`end` patterns were ASCII-only.
`namespace «Foo Bar»` or `namespace 𝒟` therefore never opened a scope and
every declaration inside was catalogued with an empty namespace.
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


class QuotedNamespaceTests(unittest.TestCase):
    def test_quoted_namespace_with_space(self):
        decls = parse_source(
            "namespace «Foo Bar»\n"
            "def bar : Nat := 1\n"
            "end «Foo Bar»\n"
            "def baz : Nat := 1\n"
        )
        self.assertEqual(
            [(d["name"], d["namespace"]) for d in decls],
            [("«Foo Bar».bar", "«Foo Bar»"), ("baz", "")],
        )

    def test_unicode_namespace(self):
        decls = parse_source(
            "namespace 𝒟\n"
            "def baz : Nat := 1\n"
            "end 𝒟\n"
            "def qux : Nat := 1\n"
        )
        self.assertEqual(
            [(d["name"], d["namespace"]) for d in decls],
            [("𝒟.baz", "𝒟"), ("qux", "")],
        )

    def test_quoted_component_containing_a_dot(self):
        # `Foo.«a.b»` is two components; `end «a.b»` leaves `Foo` open.
        decls = parse_source(
            "namespace Foo.«a.b»\n"
            "def bar : Nat := 1\n"
            "end «a.b»\n"
            "def baz : Nat := 1\n"
            "end Foo\n"
        )
        self.assertEqual(
            [(d["name"], d["namespace"]) for d in decls],
            [("Foo.«a.b».bar", "Foo.«a.b»"), ("Foo.baz", "Foo")],
        )

    def test_quoted_section_label(self):
        decls = parse_source(
            "namespace Foo\n"
            "section «my section»\n"
            "def bar : Nat := 1\n"
            "end «my section»\n"
            "def baz : Nat := 1\n"
            "end Foo\n"
        )
        self.assertEqual(
            [(d["name"], d["namespace"]) for d in decls],
            [("Foo.bar", "Foo"), ("Foo.baz", "Foo")],
        )


if __name__ == "__main__":
    unittest.main()
