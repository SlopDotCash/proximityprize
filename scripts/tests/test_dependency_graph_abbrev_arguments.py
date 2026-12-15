"""The dependency-graph generator must refuse abbreviated options.

argparse accepts any unambiguous prefix by default, so a truncated
``--out`` (or ``--o``) silently selected ``--output-dir`` and wrote the
graphs instead of refusing the mistyped command line; ``--f`` and
``--r`` likewise selected ``--format`` and ``--root``.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "dependency_analysis" / "generate_dependency_graph.py")


class AbbreviatedArgumentsTests(unittest.TestCase):
    def make_root(self, directory):
        root = Path(directory) / "root"
        (root / "ArkLib").mkdir(parents=True)
        (root / "ArkLib" / "Foo.lean").write_text(
            "import ArkLib.Bar\n", encoding="utf-8")
        (root / "ArkLib" / "Bar.lean").write_text("", encoding="utf-8")
        return root

    def test_abbreviated_options_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            out = Path(directory) / "graphs"
            for abbreviated in (
                ["--root", str(root), "--out", str(out)],
                ["--root", str(root), "--o", str(out)],
                ["--root", str(root), "--output-dir", str(out),
                 "--f", "json"],
                ["--r", str(root), "--output-dir", str(out)],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = subprocess.run(
                        [sys.executable, str(SCRIPT), *abbreviated],
                        capture_output=True, text=True)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertFalse(out.exists())

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            out = Path(directory) / "graphs"
            result = subprocess.run(
                [sys.executable, str(SCRIPT), "--root", str(root),
                 "--output-dir", str(out), "--format", "json"],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue((out / "arklib_dependencies.json").is_file())


if __name__ == "__main__":
    unittest.main()
