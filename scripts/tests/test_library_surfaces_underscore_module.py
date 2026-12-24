"""A lone underscore module component is quoted like a keyword.

``_`` matches the plain-component pattern, but in Lean it is the hole
token, not an identifier: ``ArkLib/_.lean`` is the module
``ArkLib.«_»``, and generating ``import ArkLib._`` produced an umbrella
that does not parse as an import of that module.
"""
import importlib.util
from pathlib import Path
import unittest

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces_underscore",
    Path(__file__).resolve().parents[1] / "update-library-surfaces.py")
SURFACES = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(SURFACES)


class UnderscoreModuleTests(unittest.TestCase):
    def test_lone_underscore_is_quoted(self):
        self.assertEqual(
            SURFACES.module_name("ArkLib/_.lean"), "ArkLib.«_»")
        self.assertEqual(
            SURFACES.module_name("ArkLib/_/Foo.lean"), "ArkLib.«_».Foo")

    def test_plain_and_keyword_components_unchanged(self):
        self.assertEqual(
            SURFACES.module_name("ArkLib/Foo.lean"), "ArkLib.Foo")
        self.assertEqual(
            SURFACES.module_name("ArkLib/where.lean"), "ArkLib.«where»")
        self.assertEqual(
            SURFACES.module_name("ArkLib/Foo-Bar.lean"),
            "ArkLib.«Foo-Bar»")


if __name__ == "__main__":
    unittest.main()
