"""The citation map is JSON; a non-JSON output is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "kb" / "extract_lean_citations.py"


class CitationsNonJsonOutputTests(unittest.TestCase):
    def run_extract(self, root, output):
        lean_root = root / "ArkLib"
        lean_root.mkdir(exist_ok=True)
        (lean_root / "Foo.lean").write_text(
            "/-- See [doe2026]. -/\ntheorem foo : True := trivial\n",
            encoding="utf-8")
        references = root / "references.json"
        references.write_text('{"entries": {"doe2026": {}}}', encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--lean-root", str(lean_root),
             "--references-json", str(references),
             "--bib", str(root / "missing.bib"),
             "--output", str(output)], capture_output=True, text=True)

    def test_non_json_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "export", "map.json.gz",
                         "Foo.lean"):
                output = root / name
                output.write_text("keep me\n", encoding="utf-8")
                result = self.run_extract(root, output)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(output.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("lean-citations.json", "lean-citations.JSON"):
                output = root / name
                result = self.run_extract(root, output)
                self.assertEqual(result.returncode, 0,
                                 result.stdout + result.stderr)
                self.assertIn("doe2026", output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
