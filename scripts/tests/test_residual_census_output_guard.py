"""Census outputs must not overwrite sources or each other.

`--out` pointed at a scanned `.lean` source replaced it with JSON and
exited 0, `--wiki-out` did the same with Markdown, `--out` equal to
`--wiki-out` silently lost the JSON to the wiki write, and a directory
squatting on `--out` tracebacked from the atomic rename.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "residual_census.py"


class OutputGuardTests(unittest.TestCase):
    def fixture(self, root: Path) -> Path:
        source = root / "ArkLib" / "Data" / "A.lean"
        source.parent.mkdir(parents=True)
        source.write_text("def FooResidual : Prop := True\n", encoding="utf-8")
        return source

    def run_census(self, root: Path, *args: str):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root), *args],
            capture_output=True, text=True)

    def assert_refused(self, result):
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)

    def test_out_over_source_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = self.fixture(root)
            result = self.run_census(root, "--out", str(source))
            self.assert_refused(result)
            self.assertIn("FooResidual", source.read_text(encoding="utf-8"))

    def test_wiki_over_source_refused_and_json_not_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = self.fixture(root)
            out = root / "census.json"
            result = self.run_census(
                root, "--out", str(out), "--wiki-out", str(source))
            self.assert_refused(result)
            self.assertIn("FooResidual", source.read_text(encoding="utf-8"))
            self.assertFalse(out.exists())

    def test_out_equal_wiki_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            same = root / "same.out"
            result = self.run_census(
                root, "--out", str(same), "--wiki-out", str(same))
            self.assert_refused(result)
            self.assertFalse(same.exists())

    def test_symlinked_lean_source_is_not_replaced(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = self.fixture(root)
            target = root / "payload.txt"
            source.rename(target)
            source.symlink_to(target)
            self.assert_refused(self.run_census(root, "--out", str(source)))
            self.assertTrue(source.is_symlink())

    def test_nested_outputs_are_refused_before_json_write(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            out = root / "report"
            self.assert_refused(self.run_census(
                root, "--out", str(out), "--wiki-out", str(out / "report.md")))
            self.assertFalse(out.exists())

    def test_squatted_out_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self.fixture(root)
            out = root / "dir.json"
            out.mkdir()
            result = self.run_census(root, "--out", str(out))
            self.assert_refused(result)
            self.assertTrue(out.is_dir())


if __name__ == "__main__":
    unittest.main()
