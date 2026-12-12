"""Tests for scripts/update-library-surfaces.py.

Extension library globs must own every extension module, including parents.
`extension_globs` compresses a subtree with no canonical module into a single
glob. When the subtree root is itself an extension module, the glob must also
cover that root module: Lake's `X.+` (`.submodules`) matches only strict
submodules of `X`, while `X.*` (`.andSubmodules`) matches `X` itself and its
submodules (see `Glob.ofString?` in Lake's `Load/Toml.lean`).
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "update_library_surfaces",
    Path(__file__).parents[1] / "update-library-surfaces.py",
)
surfaces = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(surfaces)


class UpdateLibrarySurfacesTests(unittest.TestCase):
    def test_missing_lakefile_markers_leave_generated_files_unchanged(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            (root / "lakefile.toml").write_text("no markers\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit):
                    surfaces.main()
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            self.assertEqual((root / "lakefile.toml").read_text(), "no markers\n")

    def test_guillemet_path_blocks_generation_without_writing(self):
        # A filename containing a literal » can render as two quoted
        # components (both paths below emit ArkLib.«1».«2»), and no
        # quoted component can spell » itself, so generation refuses
        # the guillemet path outright before any collision check.
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib/1").mkdir(parents=True)
            (root / "ArkLib/1/2.lean").write_text("module\n")
            (root / "ArkLib/1».«2.lean").write_text("-- extension\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            (root / "lakefile.toml").write_text(
                surfaces.BEGIN + "\nold\n" + surfaces.END + "\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/1/2.lean"]}))
            outputs = ["ArkLib/1/2.lean\0ArkLib/1».«2.lean\0".encode(), ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaises(SystemExit) as raised:
                    surfaces.main()
            self.assertIn("contain »", str(raised.exception))
            self.assertIn("ArkLib/1».«2.lean", str(raised.exception))
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            self.assertIn("old", (root / "lakefile.toml").read_text())

    def test_duplicate_lakefile_blocks_are_refused(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "ArkLib.lean").write_text("sentinel\n")
            block = surfaces.BEGIN + "\nSTALE-DUPLICATE\n" + surfaces.END + "\n"
            (root / "lakefile.toml").write_text(block + block)
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                with self.assertRaisesRegex(SystemExit, "Duplicate"):
                    surfaces.main()
            self.assertEqual((root / "ArkLib.lean").read_text(), "sentinel\n")
            self.assertEqual((root / "lakefile.toml").read_text(), block + block)

    def test_valid_lakefile_markers_generate_surfaces(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "ArkLib").mkdir()
            (root / "ArkLib/Base.lean").write_text("module\n")
            (root / "lakefile.toml").write_text(
                surfaces.BEGIN + "\nold\n" + surfaces.END + "\n")
            (root / "scripts").mkdir()
            (root / "scripts/arklib-upstream.json").write_text(
                json.dumps({"files": ["ArkLib/Base.lean"]}))
            outputs = [b"ArkLib/Base.lean\0", "", "", ""]
            with patch.object(surfaces, "ROOT", root), patch.object(
                    surfaces.subprocess, "check_output", side_effect=outputs):
                self.assertEqual(surfaces.main(), 0)
            self.assertIn("public import ArkLib.Base",
                          (root / "ArkLib.lean").read_text())
            lakefile = (root / "lakefile.toml").read_text()
            self.assertIn(surfaces.BEGIN, lakefile)
            self.assertIn(surfaces.END, lakefile)
            self.assertIn("ArkLibExtensions", lakefile)
            self.assertTrue((root / "ArkLib/Downstream.lean").is_file())


def covers(module: str, globs: list[str]) -> bool:
    """Mirror Lake glob matching: bare name is exact, `X.+` is strict
    submodules only, `X.*` is the module itself plus its submodules."""
    for glob in globs:
        if glob.endswith(".+"):
            if module.startswith(glob[:-1]):
                return True
        elif glob.endswith(".*"):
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
            ["ArkLib.OracleReduction.FiatShamir.DuplexSponge.*"],
            [glob for glob in globs if "DuplexSponge" in glob and "Basic" not in glob and "Defs" not in glob],
        )
        for module in extensions:
            self.assertTrue(covers(module, globs), module)

    def test_namespace_prefix_without_own_module_uses_strict_submodules(self):
        extensions = {
            "ArkLib.Data.Array.Basic",
            "ArkLib.Data.Array.Lemmas",
        }
        # A canonical module elsewhere under Data keeps the walk from
        # compressing above the Array subtree.
        blockers = {"ArkLib.Data.Other.Canonical"}
        globs = surfaces.extension_globs(extensions, blockers)
        self.assertIn("ArkLib.Data.Array.+", globs)
        for module in extensions:
            self.assertTrue(covers(module, globs), module)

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

    def test_dotted_stem_is_one_quoted_component(self):
        # ArkLib/Foo.Bar.lean is the module ArkLib.«Foo.Bar», not
        # ArkLib.Foo.Bar (which names ArkLib/Foo/Bar.lean); splitting the
        # stem on its dot generated imports/globs for a module that does
        # not exist, and the glob walk then emitted ArkLib.«Foo.+.
        self.assertEqual(surfaces.module_name("ArkLib/Foo.Bar.lean"),
                         "ArkLib.«Foo.Bar»")
        self.assertEqual(surfaces.module_name("ArkLib/Foo/Bar.lean"),
                         "ArkLib.Foo.Bar")
        extensions = {"ArkLib.«Foo.Bar»", "ArkLib.Baz"}
        globs = surfaces.extension_globs(extensions, {"ArkLib.Canonical"})
        for module in extensions:
            self.assertTrue(covers(module, globs), module)
        self.assertNotIn("ArkLib.«Foo.+", globs)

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
