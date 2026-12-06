"""Extension library globs must own every extension module, including parents.

`extension_globs` compresses a subtree with no canonical module into a single
glob. When the subtree root is itself an extension module, the glob must also
cover that root module: Lake's `X.*` (`.submodules`) matches only strict
submodules of `X`, while `X.+` (`.andSubmodules`) matches `X` itself and its
submodules. Emitting `.*` for such a root left the root module owned by the
broader canonical ArkLib library instead of ArkLibExtensions.
"""
import importlib.util
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "update_library_surfaces",
    Path(__file__).resolve().parents[1] / "update-library-surfaces.py")
surfaces = importlib.util.module_from_spec(spec)
spec.loader.exec_module(surfaces)


def covers(module: str, globs: list[str]) -> bool:
    """Mirror Lake glob matching: bare name is exact, `X.*` is strict
    submodules only, `X.+` is the module itself plus its submodules."""
    for glob in globs:
        if glob.endswith(".*"):
            if module.startswith(glob[:-1]):
                return True
        elif glob.endswith(".+"):
            if module == glob[:-2] or module.startswith(glob[:-2] + "."):
                return True
        elif module == glob:
            return True
    return False


class ExtensionGlobsTests(unittest.TestCase):
    def test_parent_extension_module_is_covered_by_its_glob(self):
        extensions = {
            "ArkLib.OracleReduction.FiatShamir.DuplexSponge",
            "ArkLib.OracleReduction.FiatShamir.DuplexSponge.Basic",
            "ArkLib.OracleReduction.FiatShamir.DuplexSponge.Defs",
        }
        # A canonical module elsewhere under FiatShamir keeps the walk from
        # compressing above the DuplexSponge subtree.
        blockers = {"ArkLib.OracleReduction.FiatShamir.Other.Canonical"}
        globs = surfaces.extension_globs(extensions, blockers)
        self.assertEqual(
            ["ArkLib.OracleReduction.FiatShamir.DuplexSponge.+"],
            [glob for glob in globs if "DuplexSponge" in glob and "Basic" not in glob and "Defs" not in glob],
        )
        for module in extensions:
            self.assertTrue(covers(module, globs), module)

    def test_namespace_prefix_without_own_module_still_uses_and_submodules(self):
        extensions = {
            "ArkLib.Data.Array.Basic",
            "ArkLib.Data.Array.Lemmas",
        }
        # A canonical module elsewhere under Data keeps the walk from
        # compressing above the Array subtree.
        blockers = {"ArkLib.Data.Other.Canonical"}
        globs = surfaces.extension_globs(extensions, blockers)
        self.assertIn("ArkLib.Data.Array.+", globs)

    def test_canonical_module_below_prefix_is_not_compressed_across(self):
        extensions = {
            "ArkLib.Data.CodingTheory.ProximityGap",
            "ArkLib.Data.CodingTheory.ProximityGap.BCIKS20",
        }
        canonical = {"ArkLib.Data.CodingTheory.ProximityGap.BCIKS20.Canonical"}
        globs = surfaces.extension_globs(extensions, canonical)
        self.assertIn("ArkLib.Data.CodingTheory.ProximityGap", globs)
        self.assertIn("ArkLib.Data.CodingTheory.ProximityGap.BCIKS20", globs)
        self.assertNotIn("ArkLib.Data.CodingTheory.ProximityGap.+", globs)
        self.assertNotIn("ArkLib.Data.CodingTheory.ProximityGap.*", globs)
        for module in extensions:
            self.assertTrue(covers(module, globs), module)

    def test_every_extension_module_is_covered(self):
        extensions = {
            "ArkLib.A",
            "ArkLib.A.B",
            "ArkLib.A.B.C",
            "ArkLib.D",
            "ArkLib.E.F",
        }
        canonical = {"ArkLib.A.B.C.Canonical"}
        globs = surfaces.extension_globs(extensions, canonical)
        for module in extensions:
            self.assertTrue(covers(module, globs), module)


if __name__ == "__main__":
    unittest.main()
