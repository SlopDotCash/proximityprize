"""The dependency-graph import list must stop at coinductive heads.

`next_command` in generate_dependency_graph.py claims the same
vocabulary as check-research-boundary.py but missed `coinductive`
and `add_decl_doc`. Those command lines are all module-shaped
tokens, so the continuation walk swallowed them: `coinductive
ArkLib.B where` after an import added a phantom ArkLib.B edge to
the graph for an import that does not exist.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT = (Path(__file__).resolve().parents[1] / "dependency_analysis"
          / "generate_dependency_graph.py")
spec = importlib.util.spec_from_file_location("generate_dependency_graph_heads", SCRIPT)
gdg = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = gdg
spec.loader.exec_module(gdg)


class ImportHeadTests(unittest.TestCase):
    def parse(self, text):
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(text, encoding="utf-8")
            return gdg.parse_imports(str(lean_file))

    def test_import_list_stops_at_all_name_command_heads(self):
        for command in (
            "coinductive ArkLib.B where",
            'add_decl_doc ArkLib.B "docs"',
        ):
            with self.subTest(command=command):
                self.assertEqual(
                    self.parse("import ArkLib.A\n" + command + "\n"),
                    ["ArkLib.A"],
                )

    def test_real_continuation_still_an_edge(self):
        self.assertEqual(
            self.parse(
                "import ArkLib.A\n"
                "  ArkLib.B\n"
                "coinductive ArkLib.C where\n"
            ),
            ["ArkLib.A", "ArkLib.B"],
        )


if __name__ == "__main__":
    unittest.main()
