"""explore_dependencies must fail cleanly on a malformed graph JSON.

main() caught a missing file and invalid JSON syntax, but a syntactically
valid file of the wrong shape (a list, nodes/edges of the wrong type, a
node without id/type, an edge without source/target) crashed with a
KeyError/TypeError traceback -- and a directory passed as the JSON file
crashed with IsADirectoryError instead of the clean error a missing
file gets.
"""
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from unittest.mock import patch

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "dependency_analysis"))
import explore_dependencies as explore


class MalformedGraphTest(unittest.TestCase):
    def run_main(self, path):
        out, err = io.StringIO(), io.StringIO()
        with patch.object(sys, "argv", ["explore_dependencies.py", str(path)]), \
                redirect_stdout(out), redirect_stderr(err):
            code = explore.main()
        return code, out.getvalue() + err.getvalue()

    def test_wrong_shape_json_is_a_clean_error(self):
        shapes = [
            [],
            {"nodes": []},
            {"nodes": {}, "edges": []},
            {"nodes": [{"id": "ArkLib.Foo"}], "edges": []},
            {"nodes": [{"id": 1, "type": "internal"}], "edges": []},
            {"nodes": [], "edges": [{"source": "ArkLib.Foo"}]},
            {"nodes": [], "edges": [{"source": "ArkLib.Foo", "target": 2}]},
        ]
        for shape in shapes:
            with self.subTest(shape=shape), tempfile.TemporaryDirectory() as d:
                path = Path(d) / "graph.json"
                path.write_text(json.dumps(shape), encoding="utf-8")
                code, output = self.run_main(path)
                self.assertEqual(code, 1)
                self.assertIn("Error", output)

    def test_directory_is_a_clean_error(self):
        with tempfile.TemporaryDirectory() as d:
            code, output = self.run_main(Path(d))
            self.assertEqual(code, 1)
            self.assertIn("Error", output)

    def test_well_formed_graph_still_loads(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "graph.json"
            path.write_text(json.dumps({
                "nodes": [{"id": "ArkLib.Foo", "type": "internal"}],
                "edges": [],
            }), encoding="utf-8")
            code, output = self.run_main(path)
            self.assertEqual(code, 0)
            self.assertIn("Loaded 1 nodes and 0 edges", output)


if __name__ == "__main__":
    unittest.main()
