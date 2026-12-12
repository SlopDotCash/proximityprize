"""The declaration catalog must not land as a Lean source or traceback.

A not-yet-existing `--out .../New.lean` inside the scanned root was
written as JSON (only an existing `.lean` file was refused), so the next
run scanned the catalog itself as a source. A directory squatting on
`--out` tracebacked from `write_json` after the scan.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "extract_declarations.py"


class OutputGuardTests(unittest.TestCase):
    def run_extract(self, root: Path, out: Path):
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(root),
             "--out", str(out)],
            capture_output=True, text=True)

    def fixture(self, tmp: str) -> Path:
        root = Path(tmp) / "ArkLib"
        root.mkdir(parents=True)
        (root / "A.lean").write_text("def Foo : Nat := 1\n", encoding="utf-8")
        return root

    def test_new_lean_output_inside_root_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.fixture(tmp)
            out = root / "New.lean"
            result = self.run_extract(root, out)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)
            self.assertFalse(out.exists())

    def test_output_symlink_is_not_followed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.fixture(tmp)
            target = root / "note.md"
            target.write_text("original", encoding="utf-8")
            for name in ("New.lean", "catalog.json"):
                out = root / name
                out.symlink_to(target)
                result = self.run_extract(root, out)
                self.assertNotEqual(result.returncode, 0)
                self.assertNotIn("Traceback", result.stderr)
                self.assertEqual(target.read_text(encoding="utf-8"), "original")

    def test_squatted_output_refused_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.fixture(tmp)
            out = Path(tmp) / "outdir"
            out.mkdir()
            result = self.run_extract(root, out)
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
