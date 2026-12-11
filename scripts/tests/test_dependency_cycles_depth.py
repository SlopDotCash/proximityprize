"""Cycle detection handles dependency chains deeper than the recursion limit."""

import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class FindCyclesDepthTests(unittest.TestCase):
    def test_long_chain_and_cycle(self):
        depth = 2000
        graph = {f"M{i}": [f"M{i + 1}"] for i in range(depth)}
        graph[f"M{depth}"] = []
        self.assertEqual(gdg.find_cycles(graph), [])
        graph[f"M{depth}"] = [f"M{depth - 1}"]
        self.assertEqual(
            gdg.find_cycles(graph),
            [[f"M{depth - 1}", f"M{depth}", f"M{depth - 1}"]],
        )


if __name__ == "__main__":
    unittest.main()
