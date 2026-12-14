"""Modules behind a symlinked directory are part of the graph.

find_lean_files used os.walk without followlinks, so ArkLib/Linked ->
ArkLib/Data hid ArkLib.Linked.Foo from the graph entirely: no node, and
no edge for anything importing it, while the same file under its real
directory was scanned. A link back to an ancestor must still terminate,
and a link into a skipped tree such as .lake must not re-admit it.
"""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_dependency_graph.py")


class SymlinkedDirectoriesTest(unittest.TestCase):
    def test_modules_behind_a_symlinked_directory_are_scanned(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / "root"
            data = root / "ArkLib" / "Data"
            data.mkdir(parents=True)
            (data / "Foo.lean").write_text(
                "theorem t : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "Linked").symlink_to(
                data, target_is_directory=True)
            (root / "ArkLib" / "Loop").symlink_to(
                root / "ArkLib", target_is_directory=True)
            build = root / ".lake" / "build"
            build.mkdir(parents=True)
            (build / "Gen.lean").write_text(
                "theorem g : True := trivial\n", encoding="utf-8")
            (root / "ArkLib" / "Vendor").symlink_to(
                build, target_is_directory=True)
            out = Path(directory) / "graphs"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--root", str(root),
                 "--output-dir", str(out), "--format", "json"],
                capture_output=True, text=True, timeout=60)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            graph = json.loads(
                (out / "arklib_dependencies.json").read_text(encoding="utf-8"))
            self.assertEqual(
                sorted(node["id"] for node in graph["nodes"]),
                ["ArkLib.Data.Foo", "ArkLib.Linked.Foo"])


if __name__ == "__main__":
    unittest.main()
