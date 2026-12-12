"""The dependency summary's most-dependencies list must be deterministic.

`generate_text_summary` sorted modules by dependency count alone, taking
the modules from a set, so modules tied on count appeared in hash order —
the generated summary reshuffled between runs (and across the top-20
cutoff, tied modules dropped in and out), producing spurious diffs in a
generated file.
"""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import generate_dependency_graph as gdg


class SummaryTieOrderTest(unittest.TestCase):
    def test_tied_modules_are_listed_alphabetically(self):
        # graph[imported] lists importers; every ArkLib.M* module below
        # imports exactly one module, so all tie at 1 dependency.
        graph = {"ArkLib.Core": [f"ArkLib.M{i:02d}" for i in range(25)]}
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory) / "summary.txt"
            gdg.generate_text_summary(graph, str(out))
            text = out.read_text(encoding="utf-8")
        section = text.split("MODULES WITH MOST DEPENDENCIES:")[1]
        listed = [line.split(":")[0] for line in section.splitlines()
                  if line.startswith("ArkLib.M")]
        self.assertEqual(listed, [f"ArkLib.M{i:02d}" for i in range(20)])


if __name__ == "__main__":
    unittest.main()
