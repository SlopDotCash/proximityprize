"""A missing --lean-root must fail instead of writing an empty citation map."""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
SCRIPT = SCRIPTS_DIR / "kb" / "extract_lean_citations.py"


class MissingLeanRootTests(unittest.TestCase):
    def run_citations(self, tmp: Path, roots: list[Path]) -> subprocess.CompletedProcess:
        return subprocess.run(
            [sys.executable, str(SCRIPT),
             "--lean-root", *[str(r) for r in roots],
             "--output", str(tmp / "citations.json")],
            capture_output=True, text=True,
        )

    def test_missing_root_fails_without_writing_map(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            result = self.run_citations(tmp, [tmp / "does-not-exist"])
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn("does-not-exist", result.stderr)
            self.assertFalse((tmp / "citations.json").exists())

    def test_one_missing_root_among_valid_ones_fails(self):
        with tempfile.TemporaryDirectory() as tmp_name:
            tmp = Path(tmp_name)
            good = tmp / "ArkLib"
            good.mkdir()
            (good / "A.lean").write_text("-- no citations\n", encoding="utf-8")
            result = self.run_citations(tmp, [good, tmp / "does-not-exist"])
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertFalse((tmp / "citations.json").exists())


if __name__ == "__main__":
    unittest.main()
