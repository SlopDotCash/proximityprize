"""Import-list continuation lines must become dependency edges.

An import command takes a module list, and names may continue on the
following lines (`import ArkLib.A` then an indented `ArkLib.B`).
`parse_imports` only read the header line (plus one wrapped line after a
bare `import`), so every continuation name was silently dropped from the
graph -- and from the counts `explore_dependencies.py` derives from it.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT = (Path(__file__).resolve().parents[1] / "dependency_analysis"
          / "generate_dependency_graph.py")
spec = importlib.util.spec_from_file_location("generate_dependency_graph_cont", SCRIPT)
gdg = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = gdg
spec.loader.exec_module(gdg)


class ContinuationImportTests(unittest.TestCase):
    def parse(self, text):
        with tempfile.TemporaryDirectory() as td:
            lean_file = Path(td) / "Test.lean"
            lean_file.write_text(text, encoding="utf-8")
            return gdg.parse_imports(str(lean_file))

    def test_continuation_names_are_edges(self):
        self.assertEqual(
            self.parse(
                "import ArkLib.A\n"
                "  ArkLib.B ArkLib.C\n"
                "  ArkLib.«Foo-Bar»\n"
                "\n"
                "theorem x : True := trivial\n"
            ),
            ["ArkLib.A", "ArkLib.B", "ArkLib.C", "ArkLib.«Foo-Bar»"],
        )

    def test_wrapped_header_list_continues_too(self):
        self.assertEqual(
            self.parse(
                "public import\n"
                "  ArkLib.A\n"
                "  ArkLib.B\n"
                "public import ArkLib.C\n"
                "namespace Foo\n"
            ),
            ["ArkLib.A", "ArkLib.B", "ArkLib.C"],
        )

    def test_all_qualifier_line_does_not_end_list(self):
        self.assertEqual(self.parse("import\n  all\n  ArkLib.A\n"), ["ArkLib.A"])

    def test_next_command_is_not_swallowed(self):
        self.assertEqual(
            self.parse(
                "import ArkLib.A\n"
                "  ArkLib.B\n"
                "theorem x : ArkLib.NotAnImport := trivial\n"
            ),
            ["ArkLib.A", "ArkLib.B"],
        )


if __name__ == "__main__":
    unittest.main()
