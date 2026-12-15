"""The dedup report is Markdown; a non-Markdown output is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "find_dedup_candidates.py"


class DedupNonMarkdownOutputTests(unittest.TestCase):
    def run_dedup(self, root, output):
        catalog = root / "declarations.json"
        catalog.write_text('{"files": {}, "stats": {}}', encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--in", str(catalog),
             "--out", str(output)], capture_output=True, text=True)

    def test_non_markdown_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.txt", "data.json", "report", "Foo.lean",
                         "report.md.gz"):
                output = root / name
                output.write_text("keep me\n", encoding="utf-8")
                result = self.run_dedup(root, output)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(output.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_markdown_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("dedup-report.md", "dedup-report.MD",
                         "dedup-report.markdown"):
                output = root / name
                result = self.run_dedup(root, output)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("dedup-candidate report",
                              output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
