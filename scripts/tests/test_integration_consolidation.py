"""Source preservation and import-boundary regressions for upstream integration."""

import contextlib
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import tomllib
import unittest
from unittest.mock import patch


SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "integration_consolidation", SCRIPT_DIR / "check_consolidation.py")
consolidation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consolidation)
surface_spec = importlib.util.spec_from_file_location(
    "library_surfaces", SCRIPT_DIR.parent / "update-library-surfaces.py")
surfaces = importlib.util.module_from_spec(surface_spec)
surface_spec.loader.exec_module(surfaces)
remap_spec = importlib.util.spec_from_file_location(
    "remap_downstream_imports", SCRIPT_DIR / "remap_downstream_imports.py")
remap = importlib.util.module_from_spec(remap_spec)
remap_spec.loader.exec_module(remap)


class ConsolidationTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.content = "module\n\n@[expose] public section\ndef base : Nat := 1\n"
        self.write("ArkLib/Base.lean", self.content)
        self.write("ArkLib.lean", "module\npublic import ArkLib.Base\n")
        self.write("ArkLib/Research/ProximityGap/Client.lean", "import ArkLib.Base\n")
        self.write("scripts/arklib-upstream.json", json.dumps({
            "revision": "a" * 40, "files": ["ArkLib/Base.lean"]}))
        data = self.content.encode()
        self.blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

    def write(self, path, text):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def run_check(self):
        with patch.object(consolidation, "ROOT", self.root), patch.object(
            consolidation, "pinned_blobs", return_value={"ArkLib/Base.lean": self.blob}
        ):
            return consolidation.check()

    def test_downstream_can_import_pinned_canonical_module(self):
        errors, counts = self.run_check()
        self.assertEqual(errors, [])
        self.assertEqual(counts["canonical_modules"], 1)

    def test_modified_canonical_implementation_is_rejected(self):
        self.write("ArkLib/Base.lean", self.content.replace(":= 1", ":= 2"))
        errors, _ = self.run_check()
        self.assertTrue(any("Canonical source differs" in error for error in errors))

    def test_reviewed_downstream_proof_preserves_upstream_provenance(self):
        changed = self.content.replace(":= 1", ":= 2")
        self.write("ArkLib/Base.lean", changed)
        manifest_path = self.root / "scripts/arklib-upstream.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["downstream_adaptations"] = [{
            "path": "ArkLib/Base.lean", "upstream_blob": self.blob,
            "sha256": hashlib.sha256(changed.encode()).hexdigest(),
            "declarations": ["base"], "source_revision": "b" * 40,
            "reason": "Audited downstream contribution with preserved upstream interface.",
        }]
        manifest_path.write_text(json.dumps(manifest))
        errors, _ = self.run_check()
        self.assertEqual(errors, [])
        self.write("ArkLib/Base.lean", changed.replace(":= 2", ":= 3"))
        errors, _ = self.run_check()
        self.assertTrue(any("reviewed source hash" in error for error in errors))

    def test_reviewed_proof_cannot_change_its_upstream_base(self):
        manifest_path = self.root / "scripts/arklib-upstream.json"
        manifest = json.loads(manifest_path.read_text())
        manifest["downstream_adaptations"] = [{
            "path": "ArkLib/Base.lean", "upstream_blob": "wrong",
            "sha256": hashlib.sha256(self.content.encode()).hexdigest(),
            "declarations": ["base"], "source_revision": "b" * 40,
            "reason": "Reviewed proof.",
        }]
        manifest_path.write_text(json.dumps(manifest))
        errors, _ = self.run_check()
        self.assertTrue(any("different upstream base" in error for error in errors))

    def test_canonical_import_of_downstream_source_is_rejected(self):
        self.write("ArkLib/Base.lean",
                   "module\npublic import ArkLib.Research.ProximityGap.Client\n")
        errors, _ = self.run_check()
        self.assertTrue(any("imports downstream/test source" in error for error in errors))

    def test_canonical_import_of_downstream_source_on_continuation_line_is_rejected(self):
        # A downstream module listed after a same-line module escaped the old
        # single-line import regex, so the canonical/downstream boundary check
        # never saw it. Same Lean import grammar as open PR #873 / #905 cover
        # in the other import-list tools.
        self.write("ArkLib/Base.lean",
                   "module\npublic import ArkLib.Base\n"
                   "  ArkLib.Research.ProximityGap.Client\n")
        errors, _ = self.run_check()
        self.assertIn("Canonical module imports downstream/test source: "
                      "ArkLib/Base.lean -> ArkLib.Research.ProximityGap.Client", errors)

    def test_imports_follow_continuation_lines(self):
        source = (
            "import ArkLib.Base\n"
            "  ArkLib.Other\n"
            "import\n"
            "  ArkLib.Research.ProximityGap.Client\n"
            "import ArkLib.Data.Bool\n"
            "\n"
            "  ArkLib.Data.Char\n"
            "import all\n"
            "  ArkLib.Data.String\n"
            "open ArkLib.Data.Nat\n"
            "theorem t : True := trivial\n"
        )
        self.assertEqual(consolidation.imports(source), [
            "ArkLib.Base", "ArkLib.Other",
            "ArkLib.Research.ProximityGap.Client",
            "ArkLib.Data.Bool", "ArkLib.Data.Char", "ArkLib.Data.String"])

    def test_imports_stop_at_command_starts_after_imports(self):
        # Review follow-up on this PR: `attribute`, `export`, `deriving`,
        # `syntax`, `macro_rules` and `@[...]` lines after an import were
        # swallowed as module names, so a file naming a Research module in
        # one of those commands was reported as importing it.
        source = (
            "import ArkLib.Base\n"
            "attribute [simp] ArkLib.Research.ProximityGap.Client\n"
            "export ArkLib.Research.ProximityGap.Client (x)\n"
            "deriving instance Repr for ArkLib.Research.ProximityGap.Client\n"
            "syntax \"foo\" : term\n"
            "macro_rules | `(term|foo) => `(1)\n"
            "@[simp] ArkLib.Research.ProximityGap.Client\n"
            "@[simp]\n"
            "def foo := 1\n"
        )
        self.assertEqual(consolidation.imports(source), ["ArkLib.Base"])

    def test_imports_stop_at_notation_and_macro_command_starts(self):
        # Review follow-up: scoped/local/notation/macro/elab/infix-family/
        # initialize command starts after an import were likewise swallowed
        # as module names.
        for command in (
                "scoped notation \"x\" => ArkLib.Research.ProximityGap.Client",
                "local notation \"x\" => ArkLib.Research.ProximityGap.Client",
                "notation \"x\" => ArkLib.Research.ProximityGap.Client",
                "scoped instance : Inhabited Nat := ⟨0⟩",
                "local instance : Inhabited Nat := ⟨0⟩",
                "macro \"x\" : term => `(ArkLib.Research.ProximityGap.Client)",
                "elab \"x\" : term => pure default",
                "infixl:65 \" + \" => ArkLib.Research.ProximityGap.Client",
                "infixr:65 \" + \" => ArkLib.Research.ProximityGap.Client",
                "infix:65 \" + \" => ArkLib.Research.ProximityGap.Client",
                "prefix:65 \"-\" => ArkLib.Research.ProximityGap.Client",
                "postfix:65 \"!\" => ArkLib.Research.ProximityGap.Client",
                "initialize ArkLib.Research.ProximityGap.Client"):
            with self.subTest(command=command):
                self.assertEqual(
                    consolidation.imports("import ArkLib.Base\n" + command + "\n"),
                    ["ArkLib.Base"])

    def test_attribute_line_naming_research_module_is_not_an_import(self):
        self.write("ArkLib/Research/ProximityGap/Client.lean",
                   "import ArkLib.Base\n"
                   "attribute [simp] ArkLib.Research.ProximityGap.Client\n")
        errors, _ = self.run_check()
        self.assertEqual(errors, [])

    def test_missing_renamed_module_is_reported(self):
        self.write("ArkLib/Research/ProximityGap/Client.lean", "import ArkLib.Retired\n")
        errors, _ = self.run_check()
        self.assertTrue(any("Missing local import" in error for error in errors))

    def test_dotted_file_is_not_a_duplicate_of_nested_file(self):
        self.write(
            "ArkLib/Research/ProximityGap.Client.lean", "import ArkLib.Retired\n"
        )
        errors, _ = self.run_check()
        self.assertFalse(
            any(
                "Duplicate local module source: "
                "ArkLib.Research.ProximityGap.Client" in error
                for error in errors
            )
        )

    def test_obsolete_local_roots_are_missing_imports_not_external_dependencies(self):
        for module in ("Research.Client", "ProximityPrize.Extensions.Proof", "ArkLibTest.Client"):
            with self.subTest(module=module):
                self.write("ArkLib/Research/ProximityGap/Client.lean", f"import {module}\n")
                errors, _ = self.run_check()
                self.assertIn(
                    "Missing local import: ArkLib/Research/ProximityGap/Client.lean -> " + module,
                    errors)

    def test_escaped_arklib_root_is_the_same_local_module(self):
        # Lean resolves «ArkLib».Foo to ArkLib.Foo. A canonical file must not
        # reach a downstream module by quoting the root, on one line or split.
        cases = (
            "public meta import all «ArkLib».Research.ProximityGap.Client\n",
            "import «ArkLib».«Research».«ProximityGap».Client\n",
            "public import\n  «ArkLib».Research.ProximityGap.Client\n",
        )
        expected = ("Canonical module imports downstream/test source: "
                    "ArkLib/Base.lean -> ArkLib.Research.ProximityGap.Client")
        for source in cases:
            with self.subTest(source=source.strip()):
                self.write("ArkLib/Base.lean", "module\n" + source)
                errors, _ = self.run_check()
                self.assertIn(expected, errors)

    def test_escaped_obsolete_roots_are_missing_imports(self):
        for module, token in (
            ("Research.Client", "«Research».Client"),
            ("ProximityPrize.Extensions.Proof", "«ProximityPrize».Extensions.Proof"),
            ("ArkLibTest.Client", "«ArkLibTest».Client"),
        ):
            with self.subTest(module=module):
                self.write("ArkLib/Research/ProximityGap/Client.lean", f"import {token}\n")
                errors, _ = self.run_check()
                self.assertIn(
                    "Missing local import: ArkLib/Research/ProximityGap/Client.lean -> " + module,
                    errors)

    def test_quoted_dotted_component_is_not_a_flattened_local_path(self):
        # «ArkLib.Research».Client is one atomic first component, not ArkLib.Research.
        self.write("ArkLib/Base.lean", "module\nimport «ArkLib.Research».Client\n")
        errors, _ = self.run_check()
        self.assertFalse(any("ArkLib.Research.Client" in error for error in errors))
        self.assertFalse(any("Missing local import" in error for error in errors))

    def test_escaped_umbrella_reexport_names_the_canonical_module(self):
        self.write("ArkLib.lean", "module\npublic import «ArkLib».Base\n")
        errors, _ = self.run_check()
        self.assertEqual(errors, [])

    def test_downstream_escaped_import_of_canonical_module_is_allowed(self):
        self.write("ArkLib/Research/ProximityGap/Client.lean", "import «ArkLib».Base\n")
        errors, _ = self.run_check()
        self.assertEqual(errors, [])

    def test_cycle_in_downstream_extensions_is_reported(self):
        self.write("ArkLib/Research/ProximityGap/Client.lean",
                   "import ArkLib.Research.ProximityGap.Other\n")
        self.write("ArkLib/Research/ProximityGap/Other.lean",
                   "import ArkLib.Research.ProximityGap.Client\n")
        errors, _ = self.run_check()
        self.assertTrue(any("Import cycle:" in error for error in errors))

    def test_umbrella_cannot_silently_omit_source(self):
        self.write("ArkLib.lean", "module\n")
        errors, _ = self.run_check()
        self.assertTrue(any("re-export every canonical module" in error for error in errors))

    def test_comments_and_strings_do_not_create_import_edges(self):
        source = ("/- import ArkLib.Research.ProximityGap.Fake\n/- nested -/ -/\n"
                  'def text := "import ArkLib.Research.ProximityGap.Fake"\n'
                  "module\npublic import\n  ArkLib.Base\nimport all ArkLib.Other\n")
        self.assertEqual(consolidation.imports(source), ["ArkLib.Base", "ArkLib.Other"])


class LibrarySurfaceGenerationTests(unittest.TestCase):
    @staticmethod
    def glob_matches(glob, module):
        if glob.endswith(".*"):
            prefix = glob[:-2]
            return module == prefix or module.startswith(prefix + ".")
        if glob.endswith(".+"):
            return module.startswith(glob[:-2] + ".")
        return module == glob

    def test_specialized_sources_keep_distinct_owners_and_complete_umbrellas(self):
        with tempfile.TemporaryDirectory(prefix="library-surfaces-") as directory:
            root = Path(directory)
            sources = {
                "ArkLib/Base.lean": "module\n@[expose] public section\ndef base : Nat := 1\n",
                "ArkLib/Data/Ordinary.lean": "def ordinary : Nat := 1\n",
                "ArkLib/ToMathlib/Fast.lean": "def fast : Nat := 1\n",
                "ArkLib/ToMathlib/GHSZ02LargeNProof.lean": "def expensive : Nat := 1\n",
                "ArkLib/Extensions.lean": "-- generated extension umbrella\n",
                "ArkLib/Extensions/Data/Proof.lean": "theorem extensionProof : True := trivial\n",
                "ArkLib/Extensions/Deep/Nested.lean": "theorem nestedProof : True := trivial\n",
                "ArkLib/Extensions/Café.lean": "theorem cafeProof : True := trivial\n",
                "ArkLib/Compatibility/Proof.lean": "theorem compatibilityProof : True := trivial\n",
                "ArkLib/Compatibility/Deep/Nested.lean": "theorem nestedCompat : True := trivial\n",
                "ArkLib/Compatibility/Café.lean": "theorem cafeCompat : True := trivial\n",
                "ArkLib/Downstream.lean": "-- generated downstream umbrella\n",
                "ArkLib/Research/ProximityGap.lean": "import ArkLib.Base\n",
                "ArkLib/Research/ProximityGap/Client.lean": "import ArkLib.Base\n",
                "ArkLib/Tests/Client.lean": "import ArkLib.Base\n",
            }
            for name, text in sources.items():
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            scripts = root / "scripts"
            scripts.mkdir()
            (scripts / "arklib-upstream.json").write_text(json.dumps({
                "revision": "a" * 40, "files": ["ArkLib/Base.lean"]}), encoding="utf-8")
            (root / "ArkLib.lean").write_text("-- generated canonical umbrella\n", encoding="utf-8")
            (root / "lakefile.toml").write_text(
                'name = "SurfaceFixture"\n'
                '[[lean_lib]]\nname = "ArkLib"\nrequiresModuleSystem = true\n\n'
                '[[lean_lib]]\nname = "ArkLibTest"\nroots = []\n'
                'globs = ["ArkLib.Tests.+"]\nallowNonModules = true\n\n'
                + surfaces.BEGIN + "\n" + surfaces.END + "\n", encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(root)], check=True, capture_output=True)
            subprocess.run(["git", "-C", str(root), "add", "--", "ArkLib", "ArkLib.lean",
                            "scripts/arklib-upstream.json", "lakefile.toml"],
                           check=True, capture_output=True)
            with patch.object(surfaces, "ROOT", root), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(surfaces.main(), 0)

            config = tomllib.loads((root / "lakefile.toml").read_text(encoding="utf-8"))
            libraries = {library["name"]: library for library in config["lean_lib"]}
            generic = libraries["ArkLibExtensions"]["globs"]
            for module in ("ArkLib.Data.Ordinary", "ArkLib.ToMathlib.Fast"):
                with self.subTest(generic_extension=module):
                    self.assertTrue(any(self.glob_matches(glob, module) for glob in generic))
            excluded = {
                "ArkLib.Base", "ArkLib.ToMathlib.GHSZ02LargeNProof", "ArkLib.Extensions",
                "ArkLib.Extensions.Café", "ArkLib.Extensions.Data.Proof", "ArkLib.Extensions.Deep.Nested",
                "ArkLib.Compatibility.Café", "ArkLib.Compatibility.Proof", "ArkLib.Compatibility.Deep.Nested",
                "ArkLib.Downstream", "ArkLib.Research.ProximityGap",
                "ArkLib.Research.ProximityGap.Client", "ArkLib.Tests.Client",
            }
            for module in excluded:
                with self.subTest(specialized_or_excluded=module):
                    self.assertFalse(any(self.glob_matches(glob, module) for glob in generic))
            self.assertTrue(libraries["ArkLib"]["requiresModuleSystem"])
            self.assertEqual(libraries["ArkLibTest"]["globs"], ["ArkLib.Tests.+"])
            self.assertEqual(libraries["ResearchProximityPrize"]["roots"],
                             ["ArkLib.Research.ProximityGap"])
            downstream = libraries["ProximityPrizeExtensions"]
            self.assertEqual(downstream["roots"], [])
            self.assertEqual(downstream["globs"],
                             ["ArkLib.Downstream", "ArkLib.Extensions.*", "ArkLib.Compatibility.+"])
            for name in ("ArkLibTest", "ArkLibExtensions", "ResearchProximityPrize",
                         "ProximityPrizeExtensions"):
                self.assertTrue(libraries[name]["allowNonModules"])
            self.assertEqual((root / "ArkLib.lean").read_text(),
                             "module\n\npublic import ArkLib.Base\n")
            self.assertEqual((root / "ArkLib/Extensions.lean").read_text(),
                             # `é` is not a Lean identifier character, so
                             # module_name guillemet-quotes the whole component;
                             # the point is that it stays whole, not
                             # git's octal-escaped `"Caf\303\251"` form.
                             "import ArkLib.Extensions.«Café»\n"
                             "import ArkLib.Extensions.Data.Proof\n"
                             "import ArkLib.Extensions.Deep.Nested\n")
            self.assertEqual((root / "ArkLib/Downstream.lean").read_text(),
                             "import ArkLib.Extensions\n"
                             "import ArkLib.Compatibility.Deep.Nested\n"
                             "import ArkLib.Compatibility.Proof\n"
                             "import ArkLib.Compatibility.«Café»\n")

    def test_module_name_quotes_non_identifier_components(self):
        self.assertEqual(surfaces.module_name("ArkLib/Data/Proof.lean"),
                         "ArkLib.Data.Proof")
        self.assertEqual(surfaces.module_name("ArkLib/Foo-Bar/Baz.lean"),
                         "ArkLib.«Foo-Bar».Baz")
        self.assertEqual(surfaces.module_name("ArkLib/theorem.lean"),
                         "ArkLib.«theorem»")
        self.assertEqual(surfaces.module_name("ArkLib/123abc.lean"),
                         "ArkLib.«123abc»")
        # A dotted stem is ONE module component: with only
        # ArkLib/Foo.Bar-Baz.olean present, `import ArkLib.«Foo.Bar-Baz»`
        # succeeds under the pinned toolchain while the split form
        # `import ArkLib.Foo.«Bar-Baz»` looks for ArkLib/Foo/Bar-Baz.olean.
        self.assertEqual(surfaces.module_name("ArkLib/Foo.Bar-Baz.lean"),
                         "ArkLib.«Foo.Bar-Baz»")


class RemapFilterTests(unittest.TestCase):
    def test_comment_between_import_and_module_still_reaches_the_lexer(self):
        mapping = {"Old.Module": "ArkLib.Extensions.Old.Module"}
        text = "import\n-- migrated module\nOld.Module\n"
        self.assertTrue(remap.may_contain_mapped_import(text, mapping))
        self.assertFalse(
            remap.may_contain_mapped_import("import ArkLib.Base\n", mapping))


class QuotedModuleNameTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.content = "module\n\n@[expose] public section\ndef base : Nat := 1\n"
        self.write("ArkLib/Base.lean", self.content)
        self.write("ArkLib.lean", "module\npublic import ArkLib.Base\n")
        self.write("scripts/arklib-upstream.json", json.dumps({
            "revision": "a" * 40, "files": ["ArkLib/Base.lean"]}))
        data = self.content.encode()
        self.blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

    def write(self, path, text):
        target = self.root / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def run_check(self):
        with patch.object(consolidation, "ROOT", self.root), patch.object(
            consolidation, "pinned_blobs", return_value={"ArkLib/Base.lean": self.blob}
        ):
            return consolidation.check()

    def test_module_name_quotes_dotted_components(self):
        self.assertEqual(consolidation.module_name("ArkLib/Foo.Bar.lean"), "ArkLib.«Foo.Bar»")
        self.assertEqual(consolidation.module_name("Data/Proof.lean"), "Data.Proof")

    def test_local_import_target_requotes_dotted_component(self):
        for token in ("ArkLib.«Foo.Bar»", "«ArkLib».«Foo.Bar»"):
            with self.subTest(token=token):
                self.assertEqual(consolidation.local_import_target(token), "ArkLib.«Foo.Bar»")

    def test_quoted_import_of_dotted_file_resolves(self):
        self.write("ArkLib/Foo.Bar.lean", "import ArkLib.Base\n")
        for spelling in ("ArkLib.«Foo.Bar»", "«ArkLib».«Foo.Bar»"):
            with self.subTest(spelling=spelling):
                self.write("ArkLib/Uses.lean", f"import {spelling}\n")
                errors, _ = self.run_check()
                self.assertFalse(any("Missing local import" in error for error in errors))

    def test_nested_file_is_distinct_from_dotted_file(self):
        self.write("ArkLib/Foo.Bar.lean", "import ArkLib.Base\n")
        self.write("ArkLib/Foo/Bar.lean", "import ArkLib.Base\n")
        self.write("ArkLib/Uses.lean", "import ArkLib.Foo.Bar\nimport ArkLib.«Foo.Bar»\n")
        errors, _ = self.run_check()
        self.assertFalse(any("Duplicate local module source" in error for error in errors))
        self.assertFalse(any("Missing local import" in error for error in errors))
        (self.root / "ArkLib/Foo/Bar.lean").unlink()
        errors, _ = self.run_check()
        self.assertIn("Missing local import: ArkLib/Uses.lean -> ArkLib.Foo.Bar", errors)


if __name__ == "__main__":
    unittest.main()
