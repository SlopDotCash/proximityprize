"""The dependency summary's most-dependencies list ranks internal modules."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))

import generate_dependency_graph as gdg


class SummaryTopInternalTest(unittest.TestCase):
    def test_external_modules_do_not_eat_the_top_20(self):
        graph = {}
        for i in range(20):
            for j in range(30):
                graph.setdefault(f"Leaf{j}", []).append(f"Ext{i}")
        for i in range(5):
            graph.setdefault("ArkLib.Core", []).append(f"ArkLib.Mod{i}")
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "summary.txt"
            gdg.generate_text_summary(graph, str(out))
            text = out.read_text(encoding="utf-8")
        section = text.split("MODULES WITH MOST DEPENDENCIES:")[1]
        listed = [line for line in section.splitlines() if line.startswith("ArkLib.Mod")]
        self.assertEqual(listed, [f"ArkLib.Mod{i}: 1 dependencies" for i in range(5)])


if __name__ == "__main__":
    unittest.main()
