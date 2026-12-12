"""`module_of` must quote path components that are not plain identifiers.

A residual pinned in `ArkLib/Foo.Bar.lean` lives in module
`ArkLib.«Foo.Bar»`, and one in `ArkLib/Foo-Bar.lean` in `ArkLib.«Foo-Bar»`.
`module_of` joined path components with dots verbatim, producing
`ArkLib.Foo.Bar` / `ArkLib.Foo-Bar`: the generated audit file then imported
a different (or unparseable) module, and the inventory comparison never
matched the module Lean reports.
"""

from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import axiom_audit
import forbidden_tokens


class ModuleOfTest(unittest.TestCase):
    def test_plain_components_unchanged(self):
        self.assertEqual(
            axiom_audit.module_of("ArkLib/Data/Basic.lean"), "ArkLib.Data.Basic")
        self.assertEqual(
            axiom_audit.module_of("ArkLib/Foo'.lean"), "ArkLib.Foo'")

    def test_non_identifier_components_are_quoted(self):
        self.assertEqual(
            axiom_audit.module_of("ArkLib/Foo.Bar.lean"), "ArkLib.«Foo.Bar»")
        self.assertEqual(
            axiom_audit.module_of("ArkLib/Foo-Bar.lean"), "ArkLib.«Foo-Bar»")
        self.assertEqual(
            axiom_audit.module_of("ArkLib/class.lean"), "ArkLib.«class»")
        self.assertEqual(
            axiom_audit.module_of("ArkLib/2Fast.lean"), "ArkLib.«2Fast»")

    def test_inventory_matches_quoted_module(self):
        pin = forbidden_tokens.Pin(
            "Foo.residualAx", "ArkLib/Foo.Bar.lean", "sha256:" + "0" * 64, "", 1)
        output = "AXIOM-INVENTORY\tFoo.residualAx\tArkLib.«Foo.Bar»\n"
        failures, warnings = axiom_audit.check_inventory(
            output, {"Foo.residualAx": pin})
        self.assertEqual(failures, [])
        self.assertEqual(warnings, [])


if __name__ == "__main__":
    unittest.main()
