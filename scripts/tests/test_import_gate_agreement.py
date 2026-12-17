"""The source gates and dependency graph must see the same live import."""
from importlib import import_module
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
sys.path.insert(0, str(SCRIPTS / "integration"))
audit = import_module("audit-changed-modules")
boundary = import_module("check-research-boundary")
consolidation = import_module("check_consolidation")
graph = import_module("dependency_analysis.generate_dependency_graph")


class ImportGateAgreement(unittest.TestCase):
    def check(self, source, imports, paths, research):
        self.assertEqual(boundary.research_imports(source), research)
        self.assertEqual(audit.parse_imports(source), paths)
        self.assertEqual(consolidation.imports(source), imports)
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / "Client.lean"
            file.write_text(source, encoding="utf-8")
            self.assertEqual(graph.parse_imports(str(file)), imports)

    def test_single_line_module_header(self):
        name = "«ArkLib».Research.«Has Space»"
        for header in ("module public import ", "module prelude public import ",
                       "module import"):
            with self.subTest(header=header):
                self.check(header + name, [name], ["ArkLib/Research/Has Space.lean"],
                           [(1, name)])

    def test_escaped_root_after_qualifier(self):
        name = "«ArkLib».Research.«Has Space»"
        for header in ("module import all", "module public import Init import"):
            with self.subTest(header=header):
                imports = ["Init", name] if "Init" in header else [name]
                self.check(header + name, imports, ["ArkLib/Research/Has Space.lean"],
                           [(1, name)])

    def test_wrapped_quoted_component(self):
        name = "ArkLib.Research.«Foo.Bar -- Baz»"
        self.check("import\n-- gap\n  " + name, [name],
                   ["ArkLib/Research/Foo.Bar -- Baz.lean"], [(3, name)])

    def test_quoted_word_is_not_a_research_import(self):
        name = "ArkLib.«Foo Research.Bar»"
        self.check("import " + name, [name], ["ArkLib/Foo Research.Bar.lean"], [])

    def test_command_arguments_are_not_imports(self):
        for command in ("coinductive ArkLib.Research.Client where",
                        'add_decl_doc ArkLib.Research.Client "docs"'):
            with self.subTest(command=command):
                self.check("import ArkLib.Base\n" + command,
                           ["ArkLib.Base"], ["ArkLib/Base.lean"], [])

    def test_repeated_import_on_one_line(self):
        self.check("module public import ArkLib.Base public import ArkLib.Research.X",
                   ["ArkLib.Base", "ArkLib.Research.X"],
                   ["ArkLib/Base.lean", "ArkLib/Research/X.lean"],
                   [(1, "ArkLib.Research.X")])
