#!/usr/bin/env python3
"""A module id with an empty component has no top-level category.

Only the first component after ``ArkLib.`` was validated, so a
trailing or doubled dot (``ArkLib.Data.``, ``ArkLib.Data..Foo``) and
an unbalanced guillemet in a later component were counted in a
category the dependency generator never emitted.
"""
import importlib.util
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location(
    "generate_top_level_graph",
    ROOT / "scripts/dependency_analysis/generate_top_level_graph.py")
GRAPH = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GRAPH)


class TopLevelGraphEmptyComponentTests(unittest.TestCase):
    def test_well_formed_ids_keep_their_category(self):
        self.assertEqual(GRAPH.category_of("ArkLib.Data.Foo"), "Data")
        self.assertEqual(GRAPH.category_of("ArkLib.«Data.Science».Foo"),
                         "«Data.Science»")
        self.assertEqual(GRAPH.category_of("«ArkLib».Data"), "Data")

    def test_empty_or_unbalanced_components_have_no_category(self):
        for module_id in ("ArkLib.Data.", "ArkLib.Data..Foo",
                          "ArkLib.«Data»..Foo", "ArkLib.«Data».",
                          "ArkLib.Data.«Foo", "ArkLib.Data.Foo»",
                          "ArkLib.Data.«Foo»Bar"):
            with self.subTest(module_id=module_id):
                self.assertIsNone(GRAPH.category_of(module_id))


if __name__ == "__main__":
    unittest.main()
