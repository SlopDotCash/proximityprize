#!/usr/bin/env python3
"""A non-regular *.lean entry must fail dependency-graph generation cleanly.

find_lean_files collected every non-directory entry ending in .lean, so a
FIFO named Pipe.lean made parse_imports block forever opening it, and a
broken symlink crashed with a traceback instead of a clean error.
"""
import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_dependency_graph.py")


class NonRegularSourceTest(unittest.TestCase):
    def run_generator(self, root, out):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--output-dir", str(out), "--format", "json"],
            capture_output=True, text=True, timeout=60)

    def make_root(self, directory):
        root = Path(directory) / "root"
        (root / "ArkLib").mkdir(parents=True)
        (root / "ArkLib" / "Foo.lean").write_text(
            "theorem t : True := trivial\n", encoding="utf-8")
        return root

    def test_fifo_source_is_refused_without_blocking(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            os.mkfifo(root / "ArkLib" / "Pipe.lean")
            result = self.run_generator(root, Path(directory) / "graphs")
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("not a regular file", result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_broken_symlink_source_is_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            (root / "ArkLib" / "Broken.lean").symlink_to(
                root / "ArkLib" / "Missing.lean")
            result = self.run_generator(root, Path(directory) / "graphs")
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("not a regular file", result.stderr)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
