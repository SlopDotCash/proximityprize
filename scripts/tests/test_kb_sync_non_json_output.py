"""The bibliography export is JSON; a non-JSON output is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "sync_from_bib.py"
BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"


class SyncNonJsonOutputTests(unittest.TestCase):
    def run_sync(self, root, output):
        bib = root / "references.bib"
        bib.write_text(BIB, encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--bib", str(bib),
             "--output", str(output)], capture_output=True, text=True)

    def test_non_json_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "export", "refs.json.gz",
                         "Foo.lean"):
                output = root / name
                output.write_text("keep me\n", encoding="utf-8")
                result = self.run_sync(root, output)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(output.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("references.json", "references.JSON"):
                output = root / name
                result = self.run_sync(root, output)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("doe2026", output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
