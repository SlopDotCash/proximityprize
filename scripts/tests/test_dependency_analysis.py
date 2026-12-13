"""Tests for ArkLib dependency analysis scripts."""
import contextlib
import io
import json
import os
import sys
import tempfile
import unittest
from unittest import mock
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
DEP_DIR = SCRIPTS_DIR / "dependency_analysis"
sys.path.insert(0, str(DEP_DIR))

import explore_dependencies as explore
import generate_dependency_graph as gdg
import generate_top_level_graph as gtlg


class DependencyAnalysisTests(unittest.TestCase):

    def test_category_summary_matches_whole_name_components(self):
        data = {
            "nodes": [
                {"id": "ArkLib.Data", "type": "internal"},
                {"id": "ArkLib.Data.Basic", "type": "internal"},
                {"id": "ArkLib.Database.Foo", "type": "internal"},
                {"id": "ArkLib.ToMathlib.X", "type": "internal"},
            ],
            "edges": [],
        }
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            explore.show_category_summary(data, "Data")
        self.assertIn("ArkLib.Data.Basic (0 dependencies)", out.getvalue())
        self.assertNotIn("ArkLib.Database.Foo", out.getvalue())

        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            explore.show_category_summary(data, "To")
        self.assertIn("Category 'ArkLib.To' not found.", out.getvalue())

    def test_module_name_preserves_a_symlink_alias(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            package = root / "ArkLib"
            package.mkdir()
            (package / "Real.lean").write_text("import ArkLib.Core\n", encoding="utf-8")
            alias = package / "Alias.lean"
            try:
                alias.symlink_to("Real.lean")
            except OSError:
                self.skipTest("Creating a symlink requires platform support")
            self.assertEqual(gdg.normalize_module_name(alias, root), "ArkLib.Alias")
            self.assertEqual(
                gdg.build_dependency_graph([str(alias)], str(root)),
                {"ArkLib.Alias": [], "ArkLib.Core": ["ArkLib.Alias"]},
            )

    def test_find_lean_files_prunes_only_exact_tool_directories(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            for relative in ("ArkLib/Keep.lean", "ArkLib/x.git/Also.lean",
                             ".github/workflows/Note.lean", ".git/Skip.lean",
                             ".lake/Skip.lean"):
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("", encoding="utf-8")
            found = {Path(p).relative_to(root).as_posix()
                     for p in gdg.find_lean_files(str(root))}
            self.assertEqual(found, {"ArkLib/Keep.lean", "ArkLib/x.git/Also.lean",
                                     ".github/workflows/Note.lean"})

    def test_isolated_and_external_only_modules_are_graph_nodes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            package = root / "ArkLib"
            package.mkdir()
            (package / "Isolated.lean").write_text("", encoding="utf-8")
            (package / "ExternalOnly.lean").write_text(
                "import Mathlib.Data.Nat\n", encoding="utf-8")
            graph = gdg.build_dependency_graph(
                [str(package / "Isolated.lean"),
                 str(package / "ExternalOnly.lean")],
                str(root),
            )
            self.assertEqual(
                graph, {"ArkLib.Isolated": [], "ArkLib.ExternalOnly": []})

    def test_normalize_module_name_cross_platform(self):
        root = SCRIPTS_DIR.parent
        # Native and forward slash
        full_forward = str(root / "ArkLib" / "Data" / "Basic.lean")
        self.assertEqual(
            gdg.normalize_module_name(full_forward, str(root)),
            "ArkLib.Data.Basic",
        )
        # Windows-style backslashes or mixed separators
        full_backward = str(root).replace("/", "\\") + "\\ArkLib\\Data\\Basic.lean"
        self.assertEqual(
            gdg.normalize_module_name(full_backward, str(root)),
            "ArkLib.Data.Basic",
        )
        # Sibling directory sharing prefix must not be truncated into a false module name
        sibling_file = str(root) + "Lib/Data/Basic.lean"
        sibling_norm = gdg.normalize_module_name(sibling_file, str(root))
        self.assertNotEqual(sibling_norm, "Data.Basic")
        self.assertTrue(sibling_norm.startswith(".."))

    def test_parse_imports(self):
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                "import ArkLib.Data.Basic ArkLib.Algebra.Group\n"
                "import Mathlib.Data.Real.Basic -- ArkLib.Commented.Out\n"
                "-- import Commented.Out\n"
                "import ArkLib.G /- ArkLib.H /- nested -/ still comment -/ ArkLib.I\n"
                "import ArkLib.«a b» ArkLib.J\n",
                encoding="utf-8",
            )
            imports = gdg.parse_imports(str(lean_file))
            self.assertEqual(
                imports,
                [
                    "ArkLib.Data.Basic",
                    "ArkLib.Algebra.Group",
                    "Mathlib.Data.Real.Basic",
                    "ArkLib.G",
                    "ArkLib.I",
                    "ArkLib.«a b»",
                    "ArkLib.J",
                ],
            )

    def test_parse_imports_multiline(self):
        # Long module headers wrap the name onto the next line, as in
        # ArkLib/Data/CodingTheory/HiddenDerivative/Interpolation/
        # PartitionSupport/FiniteSurplus.lean; the import must not be dropped.
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                "module\n"
                "\n"
                "public import\n"
                "  ArkLib.Data.Basic\n"
                "public import ArkLib.Data.Other\n"
                "meta public import ArkLib.Foo\n"
                "public meta import ArkLib.Bar\n"
                "import ArkLib.Baz\n"
                "  ArkLib.Qux\n"
                "  ArkLib.Quux\n"
                "public import\n",
                encoding="utf-8",
            )
            imports = gdg.parse_imports(str(lean_file))
            self.assertEqual(
                imports,
                ["ArkLib.Data.Basic", "ArkLib.Data.Other", "ArkLib.Foo", "ArkLib.Bar",
                 "ArkLib.Baz", "ArkLib.Qux", "ArkLib.Quux"],
            )

    def test_parse_imports_multiline_comment_lines(self):
        # A comment line between a wrapped `public import` header and its
        # module name must not drop the import: the name sits below the
        # comment, not on it.
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                "module\n"
                "\n"
                "public import\n"
                "-- basic definitions\n"
                "ArkLib.Data.Basic\n"
                "public import\n"
                "\n"
                "-- note\n"
                "  ArkLib.Data.Other\n"
                "public import\n"
                "/- basic definitions -/\n"
                "ArkLib.Data.Third\n"
                "public import\n"
                "/-\n"
                "  basic definitions\n"
                "-/\n"
                "ArkLib.Data.Fourth\n"
                "public import\n"
                "ArkLib.Data.Fifth\n"
                "-- trailing note\n"
                "public import ArkLib.Data.Sixth\n",
                encoding="utf-8",
            )
            imports = gdg.parse_imports(str(lean_file))
            self.assertEqual(
                imports,
                [
                    "ArkLib.Data.Basic",
                    "ArkLib.Data.Other",
                    "ArkLib.Data.Third",
                    "ArkLib.Data.Fourth",
                    "ArkLib.Data.Fifth",
                    "ArkLib.Data.Sixth",
                ],
            )

    def test_parse_imports_ignores_imports_inside_comments(self):
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                "import ArkLib.Real\n"
                "/-\n"
                "import ArkLib.BlockCommented\n"
                "-/\n"
                "/-- import ArkLib.DocCommented -/\n"
                "-- import ArkLib.LineCommented\n"
                "import ArkLib.Second\n",
                encoding="utf-8",
            )
            self.assertEqual(
                gdg.parse_imports(str(lean_file)),
                ["ArkLib.Real", "ArkLib.Second"],
            )

    def test_parse_imports_ignores_parked_whole_file_comment(self):
        # ArkLib/Interaction/Oracle/Spec.lean is parked by wrapping the
        # whole file in a block comment; its import lines must not become
        # graph edges.
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Spec.lean"
            lean_file.write_text(
                "/-\n"
                "import ArkLib.OracleReduction.OracleInterface\n"
                "def spec := 1\n"
                "-/\n",
                encoding="utf-8",
            )
            self.assertEqual(gdg.parse_imports(str(lean_file)), [])

    def test_parse_imports_keeps_markers_inside_string_literals(self):
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                'def s := "a -- b /- not a comment"\n'
                "import ArkLib.Real\n",
                encoding="utf-8",
            )
            self.assertEqual(
                gdg.parse_imports(str(lean_file)), ["ArkLib.Real"])

    def test_parse_imports_ignores_comments_and_reads_split_imports(self):
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                "/-\nimport ArkLib.Commented.Out\n-/\n"
                'def text := "import ArkLib.InString.Out"\n'
                "public import\n  ArkLib.Data.Basic\n"
                "import all\n  Mathlib.Data.Real.Basic\n",
                encoding="utf-8",
            )
            self.assertEqual(
                gdg.parse_imports(str(lean_file)),
                ["ArkLib.Data.Basic", "Mathlib.Data.Real.Basic"],
            )

    def test_parse_imports_ignores_import_lines_inside_multiline_strings(self):
        # A line of a multi-line string literal that reads like an import
        # is not live code and must not become a graph edge.
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(
                "import ArkLib.Real\n"
                'def text := "header\n'
                "import ArkLib.InString.Out\n"
                '"\n',
                encoding="utf-8",
            )
            self.assertEqual(
                gdg.parse_imports(str(lean_file)), ["ArkLib.Real"])

    def test_root_module_import_is_recorded_as_internal(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            user = root / "ArkLib" / "User.lean"
            user.parent.mkdir()
            user.write_text("import ArkLib\nimport Mathlib.Data.Nat\n", encoding="utf-8")
            graph = gdg.build_dependency_graph([str(user)], str(root))
            # Every scanned module is a node, so ArkLib.User appears too.
            self.assertEqual(graph, {"ArkLib": ["ArkLib.User"], "ArkLib.User": []})
            json_file = root / "deps.json"
            gdg.generate_json_graph(graph, str(json_file))
            data = json.loads(json_file.read_text(encoding="utf-8"))
            node_map = {n["id"]: n["type"] for n in data["nodes"]}
            self.assertEqual(node_map, {"ArkLib": "internal", "ArkLib.User": "internal"})

    def test_json_and_top_level_graph_generation(self):
        with tempfile.TemporaryDirectory() as td:
            # Under the generator's convention graph[imported] lists its
            # importers, so this fixture means Algebra.Group imports
            # Data.Basic: the top-level edge runs importer -> imported.
            graph = {
                "ArkLib.Data.Basic": ["ArkLib.Algebra.Group", "Mathlib.Data.Nat"],
                "ArkLib.Algebra.Group": [],
            }
            json_file = Path(td) / "deps.json"
            gdg.generate_json_graph(graph, str(json_file))

            with open(json_file, "r", encoding="utf-8") as f:
                data = json.load(f)

            node_map = {n["id"]: n["type"] for n in data["nodes"]}
            self.assertEqual(node_map["ArkLib.Data.Basic"], "internal")
            self.assertEqual(node_map["ArkLib.Algebra.Group"], "internal")
            self.assertEqual(node_map["Mathlib.Data.Nat"], "external")

            dot_file = Path(td) / "top_level.dot"
            gtlg.generate_top_level_graph(str(json_file), str(dot_file))
            self.assertTrue(dot_file.exists())
            dot_content = dot_file.read_text(encoding="utf-8")
            self.assertIn('"Algebra" -> "Data";', dot_content)

    def test_text_summary_reports_dependencies_in_generator_direction(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "ArkLib" / "Foo").mkdir(parents=True)
            (root / "ArkLib" / "Bar").mkdir(parents=True)
            (root / "ArkLib" / "Foo" / "A.lean").write_text(
                "import ArkLib.Bar.B\n", encoding="utf-8")
            (root / "ArkLib" / "Bar" / "B.lean").write_text(
                "def b := 2\n", encoding="utf-8")
            files = gdg.find_lean_files(str(root))
            graph = gdg.build_dependency_graph(files, str(root))
            summary_file = root / "summary.txt"
            gdg.generate_text_summary(graph, str(summary_file))
            summary = summary_file.read_text(encoding="utf-8")
            # Foo.A imports Bar.B, so Foo.A has the dependency and Bar.B has
            # none — not the other way round, as the old summary reported.
            self.assertIn(
                "ArkLib.Foo.A (1 dependencies)\n  -> ArkLib.Bar.B", summary)
            self.assertIn("ArkLib.Bar.B (0 dependencies)", summary)
            self.assertIn("ArkLib.Foo.A: 1 dependencies", summary)

    def test_text_summary_lists_modules_directly_under_arklib(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            graph = {"ArkLib.Downstream": ["ArkLib.Data.Basic"], "ArkLib.Data.Basic": []}
            summary_file = root / "summary.txt"
            gdg.generate_text_summary(graph, str(summary_file))
            summary = summary_file.read_text(encoding="utf-8")
            self.assertIn("DOWNSTREAM MODULES:", summary)
            self.assertIn("ArkLib.Downstream (0 dependencies)", summary)

    def test_top_level_graph_follows_generator_edge_direction(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "ArkLib" / "Foo").mkdir(parents=True)
            (root / "ArkLib" / "Bar").mkdir(parents=True)
            (root / "ArkLib" / "Foo" / "A.lean").write_text(
                "import ArkLib.Bar.B\n", encoding="utf-8")
            (root / "ArkLib" / "Bar" / "B.lean").write_text(
                "def b := 2\n", encoding="utf-8")
            files = gdg.find_lean_files(str(root))
            graph = gdg.build_dependency_graph(files, str(root))
            json_file = root / "deps.json"
            gdg.generate_json_graph(graph, str(json_file))
            dot_file = root / "top_level.dot"
            gtlg.generate_top_level_graph(str(json_file), str(dot_file))
            dot_content = dot_file.read_text(encoding="utf-8")
            self.assertIn('"Foo" -> "Bar";', dot_content)
            self.assertNotIn('"Bar" -> "Foo";', dot_content)

    def test_explore_reads_generator_edges_as_imported_to_importer(self):
        # build_dependency_graph keys by the imported module, so the JSON
        # edge for "Alias imports Core" is Core -> Alias. The explorer must
        # report Core as Alias's dependency, not the other way round.
        import contextlib
        import io

        data = {
            "nodes": [
                {"id": "ArkLib.Core", "type": "internal"},
                {"id": "ArkLib.Alias", "type": "internal"},
            ],
            "edges": [{"source": "ArkLib.Core", "target": "ArkLib.Alias"}],
        }
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            explore.show_module_info(data, "ArkLib.Alias")
            explore.show_module_info(data, "ArkLib.Core")
            explore.show_top_dependencies(data, 1)
            explore.show_dependency_path(data, "ArkLib.Alias", "ArkLib.Core")
        text = out.getvalue()
        self.assertIn("Dependencies (1):\n  -> ArkLib.Core", text)
        self.assertIn("Dependents (1):\n  -> ArkLib.Alias", text)
        self.assertIn("ArkLib.Alias: 1 dependencies", text)
        self.assertIn("ArkLib.Alias -> ArkLib.Core", text)


    def test_category_summary_matches_whole_module_components(self):
        data = {
            "nodes": [
                {"id": "ArkLib.Data.Basic", "type": "internal"},
                {"id": "ArkLib.DataExtra.Foo", "type": "internal"},
                {"id": "ArkLib.Database.Bar", "type": "internal"},
            ],
            "edges": [],
        }
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            explore.show_category_summary(data, "Data")
        text = output.getvalue()
        self.assertIn("ArkLib.Data.Basic", text)
        self.assertNotIn("DataExtra", text)
        self.assertNotIn("Database", text)

    def test_top_level_graph_escapes_quotes_in_category_names(self):
        with tempfile.TemporaryDirectory() as td:
            data = {
                "nodes": [
                    {"id": 'ArkLib.«Data"X\\Y».Basic', "type": "internal"},
                    {"id": "ArkLib.Algebra.Group", "type": "internal"},
                ],
                "edges": [
                    {
                        "source": 'ArkLib.«Data"X\\Y».Basic',
                        "target": "ArkLib.Algebra.Group",
                    }
                ],
            }
            json_file = Path(td) / "deps.json"
            json_file.write_text(json.dumps(data), encoding="utf-8")
            dot_file = Path(td) / "top_level.dot"
            gtlg.generate_top_level_graph(str(json_file), str(dot_file))
            dot_content = dot_file.read_text(encoding="utf-8")
            self.assertIn('\\"', dot_content)
            self.assertNotIn('"«Data"X', dot_content)

    def test_top_level_graph_edges_are_order_independent(self):
        # The same graph with its edges listed in the opposite order must
        # render byte-identical DOT, so regenerated graphs do not churn.
        nodes = [{"id": f"ArkLib.{cat}.Module"} for cat in ("Algebra", "Data", "Proof")]
        edges = [
            {"source": "ArkLib.Data.Module", "target": "ArkLib.Algebra.Module"},
            {"source": "ArkLib.Proof.Module", "target": "ArkLib.Data.Module"},
            {"source": "ArkLib.Algebra.Module", "target": "ArkLib.Data.Module"},
        ]
        outputs = []
        with tempfile.TemporaryDirectory() as td:
            for index, ordered in enumerate((edges, list(reversed(edges)))):
                json_file = Path(td) / f"deps{index}.json"
                json_file.write_text(
                    json.dumps({"nodes": nodes, "edges": ordered}), encoding="utf-8"
                )
                dot_file = Path(td) / f"top{index}.dot"
                gtlg.generate_top_level_graph(str(json_file), str(dot_file))
                outputs.append(dot_file.read_text(encoding="utf-8"))
        self.assertEqual(outputs[0], outputs[1])

    def test_top_dependencies_ignores_self_edges_and_missing_modules(self):
        data = {
            "nodes": [
                {"id": "ArkLib.A", "type": "internal"},
                {"id": "ArkLib.B", "type": "internal"},
                {"id": "Mathlib.Other", "type": "external"},
            ],
            "edges": [
                {"source": "ArkLib.A", "target": "ArkLib.A"},
                {"source": "ArkLib.A", "target": "ArkLib.Missing"},
                {"source": "ArkLib.A", "target": "ArkLib.B"},
                {"source": "ArkLib.Missing", "target": "ArkLib.B"},
                {"source": "ArkLib.A", "target": "Mathlib.Other"},
            ],
        }
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            explore.show_top_dependencies(data, 10)
        text = output.getvalue()
        self.assertIn("ArkLib.B: 1 dependencies", text)
        self.assertNotIn("ArkLib.A:", text)
        self.assertNotIn("ArkLib.Missing:", text)
        self.assertNotIn("Mathlib.Other:", text)

    def test_top_zero_is_honoured_and_negative_limits_are_rejected(self):
        data = {"nodes": [{"id": "ArkLib.A", "type": "internal"}],
                "edges": [{"source": "ArkLib.A", "target": "ArkLib.B"}]}
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            explore.show_top_dependencies(data, 0)
        self.assertIn("Top 0 modules", output.getvalue())
        self.assertNotIn("ArkLib.A:", output.getvalue())
        with self.assertRaises(ValueError):
            explore.show_top_dependencies(data, -1)
        with tempfile.TemporaryDirectory() as td:
            json_file = Path(td) / "deps.json"
            json_file.write_text(json.dumps(data), encoding="utf-8")
            output = io.StringIO()
            argv = ["explore_dependencies.py", str(json_file), "--top", "0"]
            with mock.patch.object(sys, "argv", argv), \
                    contextlib.redirect_stdout(output):
                explore.main()
            self.assertIn("Top 0 modules", output.getvalue())

    def test_explorer_reports_missing_or_invalid_input_as_failure(self):
        with tempfile.TemporaryDirectory() as td:
            invalid = Path(td) / "deps.json"
            invalid.write_text("{not json", encoding="utf-8")
            for target in (Path(td) / "missing.json", invalid):
                with mock.patch.object(
                    sys, "argv", ["explore_dependencies.py", str(target)]
                ):
                    self.assertEqual(explore.main(), 1)

    def test_explorer_unknown_module_or_category_is_failure(self):
        data = {"nodes": [{"id": "ArkLib.A", "type": "internal"},
                          {"id": "ArkLib.B", "type": "internal"}],
                "edges": []}
        with tempfile.TemporaryDirectory() as td:
            json_file = Path(td) / "deps.json"
            json_file.write_text(json.dumps(data), encoding="utf-8")
            cases = [
                (["--info", "Nope"], 1),
                (["--category", "Nope"], 1),
                (["--path", "ArkLib.A", "Nope"], 1),
                (["--info", "ArkLib.A"], 0),
                (["--path", "ArkLib.A", "ArkLib.B"], 0),
            ]
            for extra, expected in cases:
                argv = ["explore_dependencies.py", str(json_file), *extra]
                output = io.StringIO()
                with mock.patch.object(sys, "argv", argv):
                    with contextlib.redirect_stdout(output):
                        self.assertEqual(explore.main(), expected, extra)

    def test_interactive_mode_exits_on_eof(self):
        # Ctrl-D / a piped stdin that ends without `quit` must end the
        # session, not spin printing the EOF error forever.
        import builtins
        import contextlib
        import io
        from unittest import mock

        output = io.StringIO()
        with mock.patch.object(builtins, "input", side_effect=EOFError):
            with contextlib.redirect_stdout(output):
                explore.interactive_mode({"nodes": [], "edges": []})
        self.assertNotIn("Error:", output.getvalue())


if __name__ == "__main__":
    unittest.main()
