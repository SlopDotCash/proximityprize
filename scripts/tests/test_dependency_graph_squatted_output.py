"""A squatted dependency-graph output must refuse before writing any graph.

With ``--output-dir`` left as a regular file the generator crashed with
a FileExistsError traceback from makedirs; with one output (say the
JSON) left as a directory, the DOT graph was already written before
the crash, leaving a half-updated set that looks like a fresh run.
A symlinked output would be written through to its target.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_dependency_graph.py")


class SquattedOutputTests(unittest.TestCase):
    def run_graph(self, root, out):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--output-dir", str(out), "--format", "all"],
            capture_output=True, text=True)

    def make_root(self, directory):
        root = Path(directory) / "root"
        (root / "ArkLib").mkdir(parents=True)
        (root / "ArkLib" / "Foo.lean").write_text(
            "import ArkLib.Bar\n", encoding="utf-8")
        (root / "ArkLib" / "Bar.lean").write_text("", encoding="utf-8")
        return root

    def test_output_dir_is_a_file(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            out = Path(directory) / "graphs"
            out.write_text("not a directory\n", encoding="utf-8")
            result = self.run_graph(root, out)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_one_output_is_a_directory_writes_none(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            out = Path(directory) / "graphs"
            (out / "arklib_dependencies.json").mkdir(parents=True)
            result = self.run_graph(root, out)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)
            self.assertFalse((out / "arklib_dependencies.dot").exists())
            self.assertFalse((out / "arklib_dependencies.txt").exists())

    def test_hard_linked_output_never_written_through(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            out = Path(directory) / "graphs"
            out.mkdir()
            source = root / "ArkLib" / "Foo.lean"
            (out / "arklib_dependencies.json").hardlink_to(source)
            result = self.run_graph(root, out)
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertEqual(source.read_text(), "import ArkLib.Bar\n")
            self.assertFalse((out / "arklib_dependencies.dot").exists())

    def test_output_ancestor_is_a_file(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            out = Path(directory) / "graphs"
            out.write_text("blocker")
            result = self.run_graph(root, out / "nested")
            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertNotIn("Traceback", result.stderr)

    def test_symlinked_output_is_not_written_through(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            victim = Path(directory) / "victim.txt"
            victim.write_text("original\n", encoding="utf-8")
            out = Path(directory) / "graphs"
            out.mkdir()
            (out / "arklib_dependencies.dot").symlink_to(victim)
            result = self.run_graph(root, out)
            self.assertEqual(result.returncode, 2,
                             result.stdout + result.stderr)
            self.assertEqual(victim.read_text(encoding="utf-8"), "original\n")


if __name__ == "__main__":
    unittest.main()
