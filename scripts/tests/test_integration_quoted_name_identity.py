#!/usr/bin/env python3
"""A guillemet-quoted name component is the same name as its plain spelling.

Lean: `def «foo»` and `def foo` declare the same declaration, and
`namespace «Foo»` is `namespace Foo` (the quotes are source spelling for
names that would otherwise be keywords). The integration extractor kept
the quotes in fully-qualified names, so the public-declaration audit
missed a duplicate split across the two spellings, and upstream-owner
matching in the extractor compared `«Foo».bar` against `Foo.bar` as
different declarations. A quoted component containing a dot or space is
one atomic name and stays quoted.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "integration"))
import audit_public_declarations as audit
import extract_downstream_extensions as extractor


class QuotedNameIdentityTests(unittest.TestCase):
    def test_quoted_and_plain_spellings_are_one_name(self):
        self.assertEqual(
            [r["name"] for r in audit.public_declarations("def «foo» := 1\n")],
            ["foo"])
        self.assertEqual(
            extractor.declaration_names("namespace «Foo»\ndef bar := 1\nend «Foo»\n"),
            {"Foo.bar"})
        self.assertEqual(
            extractor.declaration_names("namespace Foo\ndef «bar» := 1\nend Foo\n"),
            {"Foo.bar"})

    def test_plain_end_closes_quoted_scope(self):
        self.assertEqual(
            extractor.declaration_names(
                "namespace «Foo»\ndef bar := 1\nend Foo\ndef baz := 2\n"),
            {"Foo.bar", "baz"})
        source = ("module\npublic section «S»\ndef x := 1\nend S\n"
                  "def y := 2\n")
        self.assertEqual(
            [r["name"] for r in audit.public_declarations(source)], ["x"])

    def test_atomic_quoted_component_stays_quoted(self):
        self.assertEqual(
            extractor.declaration_names("def «a.b» := 1\n"), {"«a.b»"})
        self.assertEqual(
            extractor.declaration_names("def «a b» := 1\n"), {"«a b»"})


if __name__ == "__main__":
    unittest.main()
