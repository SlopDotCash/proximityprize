"""The explorer must find modules under their quoted spellings.

`normalize_module_name` canonicalises the queried name, so
`--info Data.Bar` looks up `ArkLib.Data.Bar`; but node ids and edge
endpoints were read raw, so a graph spelling the same modules
`«ArkLib».Data.Foo` / `ArkLib.«Data».Bar` reported the module as not
found and the category as empty. The top-level graph already reads
quoted spellings as the plain modules.
"""
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


def load(graph):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "graph.json"
        path.write_text(json.dumps(graph), encoding="utf-8")
        return explore.load_dependencies(str(path))


GRAPH = {
    "nodes": [
        {"id": "«ArkLib».Data.Foo", "type": "internal"},
        {"id": "ArkLib.«Data».Bar", "type": "internal"},
        {"id": "ArkLib.Data.Foo", "type": "internal"},
    ],
    "edges": [
        {"source": "«ArkLib».Data.Foo", "target": "ArkLib.«Data».Bar"},
        {"source": "ArkLib.Data.Foo", "target": "ArkLib.Data.Bar"},
    ],
}


class QuotedModuleExplorerTests(unittest.TestCase):
    def test_duplicate_spellings_merge_into_one_node(self):
        data = load(GRAPH)
        self.assertEqual(
            sorted(node["id"] for node in data["nodes"]),
            ["ArkLib.Data.Bar", "ArkLib.Data.Foo"])

    def test_duplicate_spellings_merge_into_one_edge(self):
        data = load(GRAPH)
        self.assertEqual(
            data["edges"],
            [{"source": "ArkLib.Data.Foo", "target": "ArkLib.Data.Bar"}])

    def test_info_and_category_find_quoted_modules(self):
        data = load(GRAPH)
        out = io.StringIO()
        with redirect_stdout(out):
            self.assertTrue(explore.show_module_info(data, "Data.Bar"))
            self.assertTrue(explore.show_category_summary(data, "Data"))
        text = out.getvalue()
        self.assertIn("Module: ArkLib.Data.Bar", text)
        self.assertIn("Dependencies (1):", text)
        self.assertIn("-> ArkLib.Data.Foo", text)
        self.assertIn("Modules (2):", text)


if __name__ == "__main__":
    unittest.main()
