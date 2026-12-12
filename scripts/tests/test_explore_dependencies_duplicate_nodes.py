"""A graph with duplicate node ids is malformed, not a bigger category.

The generator emits each module once; a hand-edited or merged graph
listing ``ArkLib.Data.Foo`` twice made the category view list it twice
and report an inflated module count, and the info view silently used
whichever copy came first.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "explore_dependencies.py")


class DuplicateNodeTests(unittest.TestCase):
    def test_duplicate_node_ids_are_refused(self):
        graph = {
            "nodes": [
                {"id": "ArkLib.Data.Foo", "type": "internal"},
                {"id": "ArkLib.Data.Foo", "type": "internal"},
            ],
            "edges": [],
        }
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "graph.json"
            path.write_text(json.dumps(graph), encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(path),
                 "--category", "Data"],
                capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("malformed", result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
