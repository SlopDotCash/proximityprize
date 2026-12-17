"""Quoted module-name spellings must land on the same graph node as the file.

`import «ArkLib».Foo` and `import ArkLib.«Foo»` import the module whose
file is `ArkLib/Foo.lean`, and `import ArkLib.«Foo.Bar»` imports
`ArkLib/Foo.Bar.lean`.  The graph keyed imported names verbatim and
derived file nodes by replacing `/` with `.`, so the escaped-root import
was classified external and dropped, `ArkLib.«Foo»` became a second node
beside `ArkLib.Foo`, and the dotted file became `ArkLib.Foo.Bar` beside
the imported `ArkLib.«Foo.Bar»` — splitting one module into two nodes and
losing its edges.
"""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class QuotedModuleNamesTest(unittest.TestCase):
    def graph(self, files):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            paths = []
            for relative, text in files.items():
                path = root / relative
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
                paths.append(str(path))
            return gdg.build_dependency_graph(paths, str(root))

    def test_escaped_root_and_quoted_component_match_file_node(self):
        graph = self.graph({
            "ArkLib/Foo.lean": "",
            "ArkLib/A.lean": "import «ArkLib».Foo\n",
            "ArkLib/B.lean": "import ArkLib.«Foo»\n",
        })
        self.assertEqual(
            sorted(graph.get("ArkLib.Foo", [])), ["ArkLib.A", "ArkLib.B"])
        self.assertNotIn("ArkLib.«Foo»", graph)
        self.assertNotIn("«ArkLib».Foo", graph)

    def test_dotted_file_matches_quoted_import(self):
        graph = self.graph({
            "ArkLib/Foo.Bar.lean": "",
            "ArkLib/A.lean": "import ArkLib.«Foo.Bar»\n",
        })
        self.assertEqual(graph.get("ArkLib.«Foo.Bar»"), ["ArkLib.A"])
        self.assertNotIn("ArkLib.Foo.Bar", graph)


if __name__ == "__main__":
    unittest.main()
