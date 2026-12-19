"""Selection logic and cache checks of the changed-module audit."""
import contextlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location("audit", SCRIPTS / "audit-changed-modules.py")
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)

A = "ArkLib/Research/ProximityGap/A.lean"
B = "ArkLib/Research/ProximityGap/B.lean"
C = "ArkLib/Research/ProximityGap/C.lean"
D = "ArkLib/Research/ProximityGap/D.lean"
LIB = "ArkLib/Data/Lib.lean"


class ParseImports(unittest.TestCase):
    def test_keeps_imports_whose_module_name_is_on_the_next_line(self):
        # Lean's import symbol consumes the newline, so the module name (or
        # `all`) may sit on the following line -- the research-boundary and
        # consolidation checks already read it that way. Dropping the edge
        # would leave the importer out of the rebuild selection when the
        # imported module changes.
        text = (
            "import\n  ArkLib.Research.ProximityGap.A\n"
            "public import\n  ArkLib.Data.Lib\n"
            "import all\n  ArkLib.Research.ProximityGap.C\n"
            "import\n  all ArkLib.Research.ProximityGap.D\n")
        self.assertEqual(audit.parse_imports(text), [A, LIB, C, D])

    def test_keeps_arklib_imports_in_every_form(self):
        text = (
            "/- header -/\n"
            "import Mathlib.Tactic\n"
            "import ArkLib.Research.ProximityGap.A\n"
            "public import ArkLib.Data.Lib\n"
            "import ArkLib.Research.ProximityGap.Frontier._Under\n"
            "import ArkLib.Research.ProximityGap.«3Fold»\n"
            "/- outer /- nested -/\nimport ArkLib.Commented.Out\n-/\n"
            "  public meta import all ArkLib.Research.ProximityGap.C ArkLib.Research.ProximityGap.D\n"
            "-- import ArkLib.Commented.Out\n"
            "theorem t : True := trivial\n")
        self.assertEqual(audit.parse_imports(text), [
            A, LIB, "ArkLib/Research/ProximityGap/Frontier/_Under.lean",
            "ArkLib/Research/ProximityGap/3Fold.lean", C, D])

    def test_multiline_imports_are_not_dropped(self):
        # Lean's import grammar consumes the newline, so module names may sit
        # on the lines after `import`, past blank or comment-only lines, and
        # `all` may sit on its own line too. Real files in this repo use the
        # bare-`import` form, e.g. ArkLib/Tests/.../FirstOrder/Squarefree.lean.
        text = (
            "import ArkLib.Data.Lib\n"
            "  ArkLib.Data.Nat\n"
            "import\n"
            "  ArkLib.Data.Int\n"
            "import ArkLib.Data.Bool\n"
            "\n"
            "  ArkLib.Data.Char\n"
            "import all\n"
            "  ArkLib.Data.String\n"
            "import ArkLib.Data.List -- trailing comment\n"
            "  ArkLib.Data.Option\n"
            "theorem t : True := trivial\n")
        self.assertEqual(audit.parse_imports(text), [
            "ArkLib/Data/Lib.lean", "ArkLib/Data/Nat.lean",
            "ArkLib/Data/Int.lean", "ArkLib/Data/Bool.lean",
            "ArkLib/Data/Char.lean", "ArkLib/Data/String.lean",
            "ArkLib/Data/List.lean", "ArkLib/Data/Option.lean"])

    def test_continuation_stops_at_the_next_command(self):
        # A line starting with a command keyword is not another module name,
        # even when it mentions an ArkLib module.
        text = (
            "import ArkLib.Data.Lib\n"
            "open ArkLib.Data.Nat\n"
            "import ArkLib.Data.Int\n"
            "theorem t : True := trivial\n"
            "def f := ArkLib.Data.Bool.foo\n")
        self.assertEqual(audit.parse_imports(text), [
            "ArkLib/Data/Lib.lean", "ArkLib/Data/Int.lean"])

    def test_continuation_stops_at_attribute_and_export_commands(self):
        # `attribute`/`export`/`@[...]` head commands whose arguments may
        # name a local declaration; the research-boundary check already
        # stops its import walk there. Swallowing the tokens invented a
        # false import edge (`ArkLib/Bar/baz.lean`) with no source file.
        for command in ("attribute [simp] ArkLib.Bar.baz",
                        "export ArkLib.Bar (baz)",
                        "@[simp] ArkLib.Bar.baz"):
            with self.subTest(command=command):
                text = ("import ArkLib.Data.Lib\n" + command +
                        "\ntheorem t : True := trivial\n")
                self.assertEqual(audit.parse_imports(text),
                                 ["ArkLib/Data/Lib.lean"])

    def test_dot_inside_quoted_component_is_not_a_separator(self):
        self.assertEqual(
            audit.parse_imports("import ArkLib.«Foo.Bar»\nimport ArkLib.Foo.Bar\n"),
            ["ArkLib/Foo.Bar.lean", "ArkLib/Foo/Bar.lean"])

    def test_keeps_imports_with_an_escaped_root_component(self):
        # Lean treats a dot-free quoted component as that component's plain
        # name, so `«ArkLib».Foo` imports the same module as `ArkLib.Foo`
        # (the consolidation check canonicalizes it the same way). Dropping
        # it would leave the importer out of the rebuild selection when the
        # imported module changes.
        text = (
            "import «ArkLib».Research.ProximityGap.A\n"
            "public import «ArkLib»\n"
            "import «ArkLib».Research.ProximityGap.«3Fold»\n"
            "import «ArkLib.Foo».Bar\n")
        self.assertEqual(audit.parse_imports(text), [
            A, "ArkLib.lean", "ArkLib/Research/ProximityGap/3Fold.lean"])


class CacheIsolation(unittest.TestCase):
    def test_target_sidecars_stay_private(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            library, mirror = root / "lib", root / "mirror"
            for suffix in (".olean", ".olean.private", ".olean.server", ".ir"):
                path = library / (A[:-5] + suffix)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"shared")
            (library / (B[:-5] + ".olean")).write_bytes(b"dependency")
            audit.mirror_cache(library, mirror, {A})
            self.assertEqual(list((mirror / A).parent.glob("A.*")), [])
            self.assertTrue((mirror / (B[:-5] + ".olean")).is_symlink())

    def test_module_compiled_in_a_kept_mirror_gets_no_cache_files(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            library, mirror = root / "lib", root / "mirror"
            for suffix in (".olean", ".ilean", ".trace"):
                path = library / (A[:-5] + suffix)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"shared")
            private = mirror / (A[:-5] + ".olean")
            private.parent.mkdir(parents=True)
            private.write_bytes(b"private")
            audit.mirror_cache(library, mirror, set())
            self.assertEqual([path.name for path in private.parent.glob("A.*")], ["A.olean"])
            self.assertEqual(private.read_bytes(), b"private")

    def test_dotted_stem_cache_files_are_not_linked_for_a_rebuild(self):
        # ArkLib/Foo.Bar.lean is imported as ArkLib.«Foo.Bar»; its cache
        # files are Foo.Bar.olean etc.  Deriving the source by splitting at
        # the first dot named ArkLib/Foo.lean instead, so the stale cache
        # files were linked into the mirror even though Foo.Bar was about
        # to be rebuilt -- exactly what mirror_cache promises not to do.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            library, mirror = root / "lib", root / "mirror"
            dotted = "ArkLib/Research/ProximityGap/Foo.Bar.lean"
            for suffix in (".olean", ".olean.private", ".trace", ".setup.json"):
                path = library / (dotted[:-5] + suffix)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"stale")
            (library / (B[:-5] + ".olean")).write_bytes(b"dependency")
            audit.mirror_cache(library, mirror, {dotted})
            parent = mirror / Path(dotted).parent
            self.assertEqual(list(parent.glob("Foo.Bar.*")), [])
            self.assertTrue((mirror / (B[:-5] + ".olean")).is_symlink())

    def test_kept_mirror_relinks_when_the_cache_moves(self):
        # A kept mirror reused with another --lake (or after the shared cache
        # moved) must not keep compiling against the previous cache's oleans:
        # that is the other-checkout version this audit exists to exclude.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            mirror = root / "mirror"
            libraries = []
            for name, content in (("lake1", b"old-checkout"), ("lake2", b"new-checkout")):
                library = root / name
                path = library / (A[:-5] + ".olean")
                path.parent.mkdir(parents=True)
                path.write_bytes(content)
                (library / "ArkLib.olean").write_bytes(content)
                libraries.append(library)
            audit.mirror_cache(libraries[0], mirror, set())
            audit.mirror_cache(libraries[1], mirror, set())
            self.assertEqual((mirror / (A[:-5] + ".olean")).read_bytes(), b"new-checkout")
            self.assertEqual((mirror / "ArkLib.olean").read_bytes(), b"new-checkout")

    def test_kept_mirror_relinks_a_broken_cache_link(self):
        # The cache was pruned and restored while the kept mirror held a link
        # into it: the broken link must not shadow the restored olean.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            library, mirror = root / "lib", root / "mirror"
            path = library / (A[:-5] + ".olean")
            path.parent.mkdir(parents=True)
            path.write_bytes(b"restored")
            link = mirror / (A[:-5] + ".olean")
            link.parent.mkdir(parents=True)
            link.symlink_to(root / "pruned.olean")
            audit.mirror_cache(library, mirror, set())
            self.assertEqual(link.read_bytes(), b"restored")

    def test_timeout_records_partial_output(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            expired = subprocess.TimeoutExpired("lean", 1, output=b"stdout", stderr=b"stderr")
            with patch.object(audit.subprocess, "run", side_effect=expired):
                _, code, _, errors = audit.compile_module(root, A, root/"mirror", root, {}, 1)
            self.assertEqual(code, 124)
            self.assertEqual(errors, ["audit: timed out"])
            self.assertIn("stdoutstderr", (root / Path(A).with_suffix(".log")).read_text())

    def test_compiling_replaces_links_and_records_the_outcome(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            shared = root / "shared.olean"
            shared.write_bytes(b"shared")
            (root / A).parent.mkdir(parents=True)
            (root / A).write_bytes(b"theorem t : True := trivial\n")
            mirror, logs = root / "mirror", root / "logs"
            target = mirror / A[:-5]
            target.parent.mkdir(parents=True)
            logs.mkdir()
            Path(str(target) + ".olean").symlink_to(shared)
            Path(str(target) + ".olean.private").symlink_to(shared)
            Path(str(target) + audit.FAILED).write_text("old\n")
            other = mirror / (B[:-5] + ".olean")
            other.symlink_to(shared)
            expected = audit.lake_text_hash((root / A).read_bytes())

            def lean(command, **_):
                self.assertFalse(Path(command[3]).is_symlink())
                Path(command[3]).write_bytes(b"private")
                return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=lean):
                _, code, _, _ = audit.compile_module(root, A, mirror, logs, {}, 1)
            self.assertEqual(code, 0)
            self.assertEqual(shared.read_bytes(), b"shared")
            self.assertTrue(other.is_symlink())
            self.assertEqual(sorted(path.name for path in target.parent.glob("A.*")),
                             ["A.olean", "A" + audit.SIDECAR])
            self.assertEqual(Path(str(target) + audit.SIDECAR).read_text().strip(), expected)

            failure = subprocess.CompletedProcess([], 1, stdout="A.lean:1:0: error: no\n",
                                                  stderr="")
            with patch.object(audit.subprocess, "run", return_value=failure):
                _, code, _, errors = audit.compile_module(root, A, mirror, logs, {}, 1)
            self.assertEqual(code, 1)
            self.assertEqual(errors, ["A.lean:1:0: error: no"])
            self.assertEqual([path.name for path in target.parent.glob("A.*")],
                             ["A" + audit.FAILED])


class GitPaths(unittest.TestCase):
    def test_non_ascii_and_newline_paths_survive_unquoted(self):
        # Without -z, git C-quotes these paths; the quoted line does not
        # end in .lean, so the audit silently dropped the module.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            names = ["ArkLib/Research/Café.lean",
                     "ArkLib/Research/Line\nBreak.lean"]
            for name in names:
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("def a : Nat := 1\n", encoding="utf-8")
            subprocess.run(["git", "add", "-A"], cwd=root, check=True)
            self.assertEqual(
                sorted(audit.git_paths(root, "ls-files", "-z", "--",
                                       "ArkLib/Research/")),
                sorted(names))


class Select(unittest.TestCase):
    def setUp(self):
        # D imports C imports B imports A; everything imports the library module
        self.imports = {A: [LIB], B: [A, LIB], C: [B], D: [C]}

    def test_changed_module_pulls_in_every_importer(self):
        chosen = audit.select(self.imports, {B}, compiled={A, B, C, D})
        self.assertEqual(chosen, {B, C, D})

    def test_uncompiled_dependency_is_built_first(self):
        self.assertEqual(audit.select(self.imports, {C}, compiled={B, C, D}), {C, D})
        self.assertEqual(audit.select(self.imports, {B}, compiled={C, D}), {A, B, C, D})

    def test_importers_of_a_rebuilt_dependency_are_rebuilt(self):
        # B changed and needs A, which has no compiled module; C also imports A, so its
        # compiled module predates the A that is about to be built
        imports = {A: [], B: [A], C: [A]}
        self.assertEqual(audit.select(imports, {B}, compiled={B, C}), {A, B, C})
        self.assertEqual(audit.select(imports, {B}, compiled={A, B, C}), {B})

    def test_dependency_outside_the_trees_is_never_selected(self):
        chosen = audit.select(self.imports, {A}, compiled=set())
        self.assertNotIn(LIB, chosen)
        self.assertEqual(chosen, {A, B, C, D})

    def test_unknown_changed_path_is_ignored(self):
        self.assertEqual(audit.select(self.imports, {"docs/notes.lean"}, compiled=set()), set())


class Outdated(unittest.TestCase):
    def setUp(self):
        self.imports = {A: [LIB], B: [A], C: [B], D: [A]}

    def test_a_finished_run_leaves_nothing_outdated(self):
        self.assertEqual(audit.outdated(self.imports, {}), set())
        self.assertEqual(audit.outdated(self.imports, {A: 1.0, B: 2.0, C: 3.0, D: 2.0}), set())

    def test_importer_older_than_a_module_compiled_here_is_outdated(self):
        # A was compiled again after B; C imports only B and is not affected directly
        self.assertEqual(audit.outdated(self.imports, {A: 5.0, B: 2.0, C: 3.0, D: 6.0}), {B})

    def test_importer_never_compiled_here_is_outdated(self):
        self.assertEqual(audit.outdated(self.imports, {A: 1.0}), {B, D})
        self.assertEqual(audit.outdated(self.imports, {B: 1.0}), {C})


class Audited(unittest.TestCase):
    def test_keeps_an_excluded_source_only_when_a_covered_source_imports_it(self):
        root = "ArkLib/Research/ProximityGap.lean"
        bench = "ArkLib/Research/ProximityGap/Bench.lean"
        umbrella = "ArkLib/Research/ProximityGap/All.lean"
        scratch = "ArkLib/Research/ProximityGap/Scratch.lean"
        dead = "ArkLib/Research/ProximityGap/Dead.lean"
        imports = {root: [bench, LIB], bench: [umbrella, A], umbrella: [A], A: [],
                   scratch: [dead, A], dead: []}
        excluded = {bench, umbrella, scratch, dead}
        self.assertEqual(audit.audited(imports, excluded), {root, bench, umbrella, A})
        self.assertEqual(audit.audited(imports, set()), set(imports))

    def test_the_library_root_reaches_the_workbench_and_the_umbrella(self):
        root = Path(__file__).resolve().parents[2]
        excluded = audit.research_exclusions()
        tracked = subprocess.check_output(
            ["git", "ls-files", "--", "ArkLib/Research/"], cwd=root, text=True).splitlines()
        wanted = [path for path in tracked
                  if path == "ArkLib/Research/ProximityGap.lean" or path in excluded]
        imports = {path: audit.parse_imports((root / path).read_text(encoding="utf-8"))
                   for path in wanted if (root / path).is_file()}
        covered = audit.audited(imports, excluded)
        self.assertIn("ArkLib/Research/ProximityGap/PROXIMITY_PRIZE_WORKBENCH.lean", covered)
        self.assertIn("ArkLib/Research/ProximityGap/All.lean", covered)
        self.assertNotIn("ArkLib/Research/ProximityGap/Scratch/TmpCheck.lean", covered)


class LakeTextHash(unittest.TestCase):
    def test_matches_values_computed_by_lean(self):
        # `#eval (mixHash 1723 (hash s)).toNat` in Lean 4.35.0
        cases = {
            "": 2433114807351286261,
            "abc": 5685835570530936180,
            "import Mathlib\n\ntheorem t : True := trivial\n": 15918801189741214880,
            "αβγ→∀ 12345678": 10199208443016428576,
        }
        for text, value in cases.items():
            self.assertEqual(audit.lake_text_hash(text.encode("utf-8")), f"{value:016x}")

    def test_ignores_carriage_returns_before_line_feeds(self):
        self.assertEqual(audit.lake_text_hash(b"a\r\nb\r\n"), audit.lake_text_hash(b"a\nb\n"))
        self.assertNotEqual(audit.lake_text_hash(b"a\nb\n"), audit.lake_text_hash(b"a\nb"))


def write_trace(path: Path, source: str, value: str) -> None:
    """A trace file with the nesting Lake uses for a module's inputs."""
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps({
        "schemaVersion": "2025-09-10",
        "depHash": "0000000000000001",
        "inputs": [
            ["deps", [["imports", [["ArkLib.Other:importAllArts", "aaaaaaaaaaaaaaaa"]]]]],
            ["Lean 4.35.0", "bbbbbbbbbbbbbbbb"],
            ["/some/other/checkout/" + source, value],
            ["options", [["-DautoImplicit=false", "cccccccccccccccc"]]],
        ]}), encoding="utf-8")


class CacheOrigin(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.library = Path(self.directory.name) / "library"
        self.mirror = Path(self.directory.name) / "mirror"
        for base in (self.library, self.mirror):
            (base / "ArkLib/Research/ProximityGap").mkdir(parents=True)

    def tearDown(self):
        self.directory.cleanup()

    def test_reads_the_hash_of_the_module_source_only(self):
        trace = self.library / (A[:-5] + ".trace")
        write_trace(trace, A, "1234567890abcdef")
        self.assertEqual(audit.recorded_source_hash(trace, A), "1234567890abcdef")
        self.assertIsNone(audit.recorded_source_hash(trace, B))

    def test_unreadable_trace_has_no_hash(self):
        trace = self.library / (A[:-5] + ".trace")
        self.assertIsNone(audit.recorded_source_hash(trace, A))
        trace.write_text("legacy 12345", encoding="utf-8")
        self.assertIsNone(audit.recorded_source_hash(trace, A))
        trace.write_text("[1, 2]", encoding="utf-8")
        self.assertIsNone(audit.recorded_source_hash(trace, A))

    def test_cache_module_is_described_by_its_trace(self):
        write_trace(self.library / (A[:-5] + ".trace"), A, "1111111111111111")
        self.assertIsNone(audit.cached_source_hash(self.library, self.mirror, A))
        shared = self.library / (A[:-5] + ".olean")
        shared.write_bytes(b"olean")
        self.assertEqual(audit.cached_source_hash(self.library, self.mirror, A),
                         "1111111111111111")
        (self.mirror / (A[:-5] + ".olean")).symlink_to(shared)
        self.assertFalse(audit.compiled_here(self.mirror, A))
        self.assertEqual(audit.cached_source_hash(self.library, self.mirror, A),
                         "1111111111111111")

    def test_module_compiled_by_an_earlier_run_is_described_by_its_sidecar(self):
        write_trace(self.library / (A[:-5] + ".trace"), A, "1111111111111111")
        (self.library / (A[:-5] + ".olean")).write_bytes(b"shared")
        (self.mirror / (A[:-5] + ".olean")).write_bytes(b"private")
        self.assertTrue(audit.compiled_here(self.mirror, A))
        self.assertIsNone(audit.cached_source_hash(self.library, self.mirror, A))
        (self.mirror / (A[:-5] + audit.SIDECAR)).write_text("2222222222222222\n",
                                                             encoding="utf-8")
        self.assertEqual(audit.cached_source_hash(self.library, self.mirror, A),
                         "2222222222222222")

    def test_reports_modules_outside_the_audit_built_from_another_text(self):
        root = Path(self.directory.name) / "root"
        (root / "ArkLib/Data").mkdir(parents=True)
        (root / "ArkLib/Research/ProximityGap").mkdir(parents=True)
        (self.library / "ArkLib/Data").mkdir(parents=True)
        for source, text, recorded in (
                (LIB, b"-- current\n", audit.lake_text_hash(b"-- other\n")),
                ("ArkLib/Data/Same.lean", b"-- same\n", audit.lake_text_hash(b"-- same\n")),
                (A, b"-- audited\n", "0000000000000000")):
            (root / source).write_bytes(text)
            (self.library / (source[:-5] + ".olean")).write_bytes(b"olean")
            write_trace(self.library / (source[:-5] + ".trace"), source, recorded)
        (self.library / "ArkLib/Data/Orphan.olean").write_bytes(b"olean")
        self.assertEqual(audit.outside_mismatches(root, self.library, {A}), [LIB])


class AxiomSweep(unittest.TestCase):
    def test_roots_load_and_name_every_covered_module(self):
        root = "ArkLib/Research/ProximityGap.lean"
        review = "ArkLib/Tests/ProximityPrize/Review.lean"
        imports = {root: [A], A: [B], B: [], C: [B], review: [A]}
        # the root's name is a prefix of A, B and C; nothing imports C or the review
        self.assertEqual(audit.sweep_roots(imports), [
            "ArkLib.Research.ProximityGap", "ArkLib.Research.ProximityGap.C",
            "ArkLib.Tests.ProximityPrize.Review"])

    def test_without_a_prefix_module_every_name_is_a_root(self):
        self.assertEqual(audit.sweep_roots({A: [B], B: []}), [
            "ArkLib.Research.ProximityGap.A", "ArkLib.Research.ProximityGap.B"])

    def test_roots_quote_components_that_are_not_plain_identifiers(self):
        # ArkLib/Foo.Bar.lean is the module ArkLib.«Foo.Bar»; handing the
        # sweep ArkLib.Foo.Bar names ArkLib/Foo/Bar.lean instead, so the
        # dotted module is never loaded or reported.  Leading-digit and
        # keyword components need the same quoting.
        imports = {
            "ArkLib/Research/ProximityGap/Foo.Bar.lean": [],
            "ArkLib/Research/ProximityGap/3Fold.lean": [],
            "ArkLib/Research/ProximityGap/theorem.lean": [],
        }
        self.assertEqual(audit.sweep_roots(imports), [
            "ArkLib.Research.ProximityGap.«3Fold»",
            "ArkLib.Research.ProximityGap.«Foo.Bar»",
            "ArkLib.Research.ProximityGap.«theorem»",
        ])

    def test_reports_only_declarations_outside_the_standard_axioms(self):
        report = {"declarations": [
            {"name": "good", "module": "M", "axioms": ["propext", "Quot.sound"]},
            {"name": "none", "module": "M", "axioms": []},
            {"name": "unfinished", "module": "M", "axioms": ["sorryAx", "propext"]},
            {"name": "assumed", "module": "N", "axioms": ["Classical.choice", "extra"]}]}
        self.assertEqual(audit.tainted(report), [
            {"name": "unfinished", "module": "M", "axioms": ["sorryAx"]},
            {"name": "assumed", "module": "N", "axioms": ["extra"]}])

    def test_sweep_reads_the_report_and_fails_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "axioms.json"

            def sweep(command, **_):
                self.assertEqual(command[:2], ["lean", "--run"])
                self.assertEqual(command[3:], ["--root", "X", "--root", "Y", "--out", str(out)])
                out.write_text(json.dumps({"declarationCount": 2, "declarations": [
                    {"name": "t", "module": "X", "axioms": ["sorryAx"]},
                    {"name": "u", "module": "Y", "axioms": ["propext"]}]}))
                return subprocess.CompletedProcess(command, 0, stdout="", stderr="")

            with patch.object(audit.subprocess, "run", side_effect=sweep):
                total, rejected = audit.axiom_sweep(Path(directory), {}, ["X", "Y"], out)
            self.assertEqual((total, [entry["name"] for entry in rejected]), (2, ["t"]))
            # a sweep that fails leaves no report behind, even when an older one existed
            failure = subprocess.CompletedProcess([], 2, stdout="", stderr="cannot import")
            with patch.object(audit.subprocess, "run", return_value=failure), \
                    contextlib.redirect_stdout(io.StringIO()):
                self.assertIsNone(audit.axiom_sweep(Path(directory), {}, ["X"], out))


class ArgumentValidation(unittest.TestCase):
    def test_non_positive_jobs_and_timeout_are_refused(self):
        # --jobs 0 used to die in ThreadPoolExecutor with a traceback and
        # exit 1; a negative --timeout made every module report a bogus
        # "timed out" failure. Both are usage errors: exit 2, no traceback.
        for argv in (["--jobs", "0"], ["--jobs", "-2"], ["--timeout", "0"],
                     ["--timeout", "-5"]):
            with patch.object(sys, "argv", ["audit", *argv, "HEAD"]), \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                with self.assertRaises(SystemExit) as caught:
                    audit.main()
            self.assertEqual(caught.exception.code, 2, argv)
            self.assertIn("must be at least 1", err.getvalue(), argv)


class StartFailures(unittest.TestCase):
    def test_unresolvable_base_exits_2_without_traceback(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            (root / ".lake/build/lib/lean/ArkLib").mkdir(parents=True)
            argv = ["audit", "no-such-base-xyz"]
            with patch.object(sys, "argv", argv), \
                    patch.object(Path, "cwd", return_value=root), \
                    contextlib.redirect_stderr(io.StringIO()) as err:
                self.assertEqual(audit.main(), 2)
            self.assertIn("ERROR:", err.getvalue())


class MissingPackages(unittest.TestCase):
    def test_cache_without_packages_directory_still_audits(self):
        # iterdir() on a missing .lake/packages crashed the run after the
        # selection summary; a cache restored without packages (or a
        # dependency-free project) simply has no package search paths.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "ArkLib/Research/A.lean"
            source.parent.mkdir(parents=True)
            source.write_text("def a : Nat := 1\n", encoding="utf-8")
            for command in (["git", "init", "-q"],
                            ["git", "config", "user.email", "t@t"],
                            ["git", "config", "user.name", "t"],
                            ["git", "add", "-A"],
                            ["git", "commit", "-qm", "base"]):
                subprocess.run(command, cwd=root, check=True)
            lake = root / ".lake"
            (lake / "build/lib/lean/ArkLib").mkdir(parents=True)
            with contextlib.redirect_stdout(io.StringIO()):
                code = audit.run(root, "HEAD", lake, root / "work", 1,
                                 ("ArkLib/Research/",), 60)
            self.assertEqual(code, 0)


class CompileModuleOutput(unittest.TestCase):
    def test_non_utf8_lean_output_reports_failure_not_decode_error(self):
        # Lean echoes source paths in diagnostics and a tracked path may
        # hold non-UTF-8 bytes; strict text decoding raised
        # UnicodeDecodeError out of compile_module instead of returning
        # the module's failure and writing its log.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / "ArkLib/Research/A.lean"
            source.parent.mkdir(parents=True)
            source.write_text("def a : Nat := 1\n", encoding="utf-8")
            fake_bin = root / "bin"
            fake_bin.mkdir()
            lean = fake_bin / "lean"
            lean.write_text(
                "#!/usr/bin/env python3\n"
                "import sys\n"
                "sys.stdout.buffer.write(b'\\xff: error: bad\\n')\n"
                "sys.exit(1)\n", encoding="utf-8")
            lean.chmod(0o755)
            import os
            env = dict(os.environ, PATH=f"{fake_bin}:{os.environ['PATH']}")
            _source, code, _seconds, errors = audit.compile_module(
                root, "ArkLib/Research/A.lean", root / "mirror",
                root / "logs", env, 60)
            self.assertEqual(code, 1)
            self.assertEqual(len(errors), 1)
            self.assertIn(": error", errors[0])
            log = root / "logs/ArkLib/Research/A.log"
            self.assertIn(": error", log.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
