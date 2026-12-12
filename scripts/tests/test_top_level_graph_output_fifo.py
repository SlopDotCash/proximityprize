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


class OutputFifoTests(unittest.TestCase):
    def test_fifo_output_is_refused_instead_of_blocking(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "graph.json"
            source.write_text(json.dumps(GRAPH), encoding="utf-8")
            fifo = Path(directory) / "graph.dot"
            os.mkfifo(fifo)
            result = subprocess.run(
                [sys.executable, str(SCRIPT), str(source), str(fifo)],
                capture_output=True,
                text=True,
                timeout=30,
            )
            self.assertNotEqual(
                result.returncode, 0, result.stdout + result.stderr
            )
            self.assertIn("not a regular file", result.stderr)


if __name__ == "__main__":
    unittest.main()
