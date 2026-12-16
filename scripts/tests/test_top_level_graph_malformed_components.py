#!/usr/bin/env python3
"""Malformed later components have no top-level category.

`category_of` validated only the category component, so ids such as
`ArkLib.Data.`, `ArkLib.Data..Foo`, and `ArkLib.Data.Foo Bar` counted a
phantom module in the Data category total of the DOT graph.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "dependency_analysis"))

from generate_top_level_graph import category_of  # noqa: E402


class MalformedComponentTests(unittest.TestCase):
    def test_malformed_ids_have_no_category(self):
        for module_id in (
            "ArkLib.Data.",
            "ArkLib.Data..Foo",
            "ArkLib.«Data».",
            "ArkLib.Data.Foo.",
            "ArkLib.Data.Foo Bar",
            "ArkLib.Data. Foo",
            "ArkLib.Data.«»",
            "ArkLib.Data.Foo»Bar",
        ):
            with self.subTest(module_id=module_id):
                self.assertIsNone(category_of(module_id))

    def test_valid_ids_keep_their_category(self):
        self.assertEqual(category_of("ArkLib.Data.Foo"), "Data")
        self.assertEqual(category_of("ArkLib.«Data».Foo"), "Data")
        self.assertEqual(category_of("«ArkLib».Data.Foo"), "Data")
        self.assertEqual(category_of("ArkLib.«Data.Science».Foo"), "«Data.Science»")
        self.assertEqual(category_of("ArkLib.Data.«Foo.Bar»"), "Data")
        self.assertIsNone(category_of("Mathlib.Data.Foo"))


if __name__ == "__main__":
    unittest.main()
