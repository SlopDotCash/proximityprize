"""Duplicate JSON members in a dependency graph must not be last-wins.

json.load kept the last spelling, so a file carrying two "nodes" lists
(or a node with two "id" members) explored the second graph and exited
0, hiding the first. load_dependencies already refuses other malformed
graph shapes; duplicate members are malformed the same way.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


class DuplicateJsonKeysTest(unittest.TestCase):
    def load(self, text):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "graph.json"
            path.write_text(text, encoding="utf-8")
            return explore.load_dependencies(str(path))

    def test_duplicate_top_level_key_is_malformed(self):
        with self.assertRaises(ValueError):
            self.load(
                '{"nodes": [{"id": "ArkLib.Foo", "type": "internal"}],'
                ' "nodes": [], "edges": []}')

    def test_duplicate_node_key_is_malformed(self):
        with self.assertRaises(ValueError):
            self.load(
                '{"nodes": [{"id": "ArkLib.Foo", "id": "ArkLib.Bar",'
                ' "type": "internal"}], "edges": []}')

    def test_well_formed_graph_still_loads(self):
        data = self.load(
            '{"nodes": [{"id": "ArkLib.Foo", "type": "internal"}],'
            ' "edges": []}')
        self.assertEqual([n["id"] for n in data["nodes"]], ["ArkLib.Foo"])


if __name__ == "__main__":
    unittest.main()
