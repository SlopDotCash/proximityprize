import importlib.util
import io
from pathlib import Path
import sys
import unittest
from contextlib import redirect_stdout

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts" / "dependency_analysis"))
SPEC = importlib.util.spec_from_file_location(
    "explore_dependencies",
    ROOT / "scripts/dependency_analysis/explore_dependencies.py")
EXPLORE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(EXPLORE)


class CountingEdges(list):
    def __init__(self, edges):
        super().__init__(edges)
        self.iterations = 0

    def __iter__(self):
        self.iterations += 1
        return super().__iter__()


def graph(edges):
    ids = {edge["source"] for edge in edges} | {edge["target"] for edge in edges}
    return {
        "nodes": [{"id": name, "type": "module"} for name in sorted(ids)],
        "edges": CountingEdges(edges),
    }


class ExplorePathSearchTests(unittest.TestCase):
    def run_path(self, data, source, target):
        out = io.StringIO()
        with redirect_stdout(out):
            found = EXPLORE.show_dependency_path(data, source, target)
        return found, out.getvalue()

    def test_edges_are_indexed_once_for_the_search(self):
        edges = [
            {"source": f"ArkLib.N{j}", "target": f"ArkLib.N{i}"}
            for i in range(60) for j in range(i + 1, 60)
        ]
        edges.append({"source": "ArkLib.N59", "target": "ArkLib.Target"})
        data = graph(edges)
        found, text = self.run_path(data, "N0", "Target")
        self.assertTrue(found)
        self.assertIn("No dependency path", text)
        self.assertEqual(data["edges"].iterations, 1)

    def test_shortest_path_and_phantom_hop(self):
        data = graph([
            {"source": "ArkLib.B", "target": "ArkLib.A"},
            {"source": "ArkLib.C", "target": "ArkLib.B"},
            {"source": "ArkLib.C", "target": "ArkLib.A"},
        ])
        found, text = self.run_path(data, "A", "C")
        self.assertTrue(found)
        self.assertIn("ArkLib.A -> ArkLib.C", text)
        data["nodes"] = [node for node in data["nodes"]
                         if node["id"] != "ArkLib.C"]
        data["nodes"].append({"id": "ArkLib.D", "type": "module"})
        data["edges"] = CountingEdges([
            {"source": "ArkLib.C", "target": "ArkLib.A"},
            {"source": "ArkLib.D", "target": "ArkLib.C"},
        ])
        found, text = self.run_path(data, "A", "D")
        self.assertTrue(found)
        self.assertIn("No dependency path", text)


if __name__ == "__main__":
    unittest.main()
