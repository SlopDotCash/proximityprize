#!/usr/bin/env python3
"""canonical_name must not alias a distinct axiom onto a pinned residual.

It collected only plain/quoted components, so `ArkLib.custom.1`
canonicalized to `ArkLib.custom` and `ArkLib.custom-foo` to
`ArkLib.custom.foo`: an unreviewed axiom could pass as the pinned one.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))
from forbidden_tokens import canonical_name


class CanonicalNameComponentsTests(unittest.TestCase):
    def test_unmatched_components_are_preserved(self):
        self.assertEqual(canonical_name("ArkLib.custom.1"), "ArkLib.custom.1")
        self.assertEqual(
            canonical_name("ArkLib.custom-foo"), "ArkLib.custom-foo")
        self.assertEqual(canonical_name("ArkLib..custom"), "ArkLib..custom")

    def test_redundant_guillemets_still_drop(self):
        self.assertEqual(canonical_name("«foo».bar"), "foo.bar")
        self.assertEqual(canonical_name("Foo.«a.b»"), "Foo.«a.b»")


if __name__ == "__main__":
    unittest.main()
