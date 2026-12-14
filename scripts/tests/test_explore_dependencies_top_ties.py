"""The explorer's top list must count each dependency once, ties by name.

show_top_dependencies counted raw edges, so a duplicated edge in the
graph JSON (an older/hand-edited graph; the generator now dedupes)
inflated a module's dependency count, and it sorted by count alone, so
tied modules appeared in edge order rather than a stable name order --
the same tie reshuffle the text summary already fixed.
"""
import io
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


def top_lines(data, limit=10):
    out = io.StringIO()
    with redirect_stdout(out):
        explore.show_top_dependencies(data, limit)
    return [line for line in out.getvalue().splitlines()
            if line.startswith("ArkLib.")]


class TopDependenciesTest(unittest.TestCase):
    def test_duplicate_edge_counts_once_and_ties_sort_by_name(self):
        data = {"nodes": [{"id": f"ArkLib.{name}", "type": "internal"}
                          for name in ("Core", "Util", "Zeta", "Alpha", "Mid")],
                "edges": [
            {"source": "ArkLib.Core", "target": "ArkLib.Zeta"},
            {"source": "ArkLib.Core", "target": "ArkLib.Zeta"},
            {"source": "ArkLib.Core", "target": "ArkLib.Alpha"},
            {"source": "ArkLib.Core", "target": "ArkLib.Mid"},
            {"source": "ArkLib.Util", "target": "ArkLib.Mid"},
        ]}
        self.assertEqual(top_lines(data), [
            "ArkLib.Mid: 2 dependencies",
            "ArkLib.Alpha: 1 dependencies",
            "ArkLib.Zeta: 1 dependencies",
        ])


if __name__ == "__main__":
    unittest.main()
