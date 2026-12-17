import json
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (
    Path(__file__).resolve().parents[1]
    / "dependency_analysis"
    / "generate_top_level_graph.py"
)
GRAPH = {"nodes": [{"id": "ArkLib.Data.Foo"}], "edges": []}


class OutputFileTests(unittest.TestCase):
    def assert_nonregular_output_refused(self, make_destination):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "graph.json"
            source.write_text(json.dumps(GRAPH), encoding="utf-8")
            destination = Path(directory) / "graph.dot"
            make_destination(destination)
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(source), str(destination)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(
                result.returncode, 0, result.stdout + result.stderr
            )
            self.assertIn("not a regular file", result.stderr)
            self.assertNotIn("Traceback", result.stderr)
            self.assertEqual(json.loads(source.read_text(encoding="utf-8")), GRAPH)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires POSIX named pipes")
    def test_fifo_output_is_refused_instead_of_blocking(self):
        self.assert_nonregular_output_refused(os.mkfifo)

    def test_directory_output_is_refused(self):
        self.assert_nonregular_output_refused(Path.mkdir)


if __name__ == "__main__":
    unittest.main()
