"""A lone underscore is not a Lean identifier component.

Lean's identifier grammar makes an exception for `_` alone: it is the
placeholder, not a name, so a module in `ArkLib/_.lean` (or under a `_`
directory) generated `import ArkLib._`, which does not parse. The quoted
spelling `ArkLib.«_»` names that module. The three import generators that
share the plain-component rule must all quote it, while `_Foo` stays plain.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit


def load(name, filename):
    spec = importlib.util.spec_from_file_location(
        name, Path(__file__).resolve().parents[1] / filename)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


surfaces = load("update_library_surfaces", "update-library-surfaces.py")
research = load("update_research_lib", "update-research-lib.py")


class UnderscoreModuleNameTests(unittest.TestCase):
    def test_lone_underscore_component_is_quoted_everywhere(self):
        for path, expected in (
            ("ArkLib/_.lean", "ArkLib.«_»"),
            ("ArkLib/_/Foo.lean", "ArkLib.«_».Foo"),
            ("ArkLib/Foo/_.lean", "ArkLib.Foo.«_»"),
        ):
            with self.subTest(path=path):
                self.assertEqual(surfaces.module_name(path), expected)
                self.assertEqual(research.module_name(path), expected)
                self.assertEqual(axiom_audit.module_of(path), expected)

    def test_underscore_prefixed_components_stay_unquoted(self):
        for module_name in (surfaces.module_name, research.module_name,
                            axiom_audit.module_of):
            self.assertEqual(module_name("ArkLib/_Foo.lean"), "ArkLib._Foo")


if __name__ == "__main__":
    unittest.main()
