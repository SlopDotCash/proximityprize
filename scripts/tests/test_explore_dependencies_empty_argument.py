"""An empty --info/--category argument must not exit 0 doing nothing.

The dispatch tested the flag values for truthiness, so ``--info ''`` and
``--category ''`` fell through to the usage hint and exited 0 -- a scripted
caller that passed an empty module name saw success with no lookup done.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis/explore_dependencies.py")


class ExploreEmptyArgumentTest(unittest.TestCase):
    def test_empty_info_and_category_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            graph = Path(directory) / "graph.json"
            graph.write_text(json.dumps({"nodes": [], "edges": []}),
                             encoding="utf-8")
            for flag in ("--info", "--category"):
                with self.subTest(flag=flag):
                    result = subprocess.run(
                        [sys.executable, str(SCRIPT), str(graph), flag, ""],
                        capture_output=True, text=True)
                    self.assertEqual(result.returncode, 1,
                                     result.stdout + result.stderr)
                    self.assertIn("not found", result.stdout)


if __name__ == "__main__":
    unittest.main()
