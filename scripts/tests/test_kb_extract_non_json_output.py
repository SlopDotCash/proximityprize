"""The declaration catalog is JSON; a non-JSON output is refused."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1] / "kb"
          / "extract_declarations.py")


class ExtractNonJsonOutputTests(unittest.TestCase):
    def run_extract(self, root, output):
        library = root / "ArkLib"
        library.mkdir(exist_ok=True)
        (library / "Foo.lean").write_text(
            "theorem foo : True := trivial\n", encoding="utf-8")
        return subprocess.run(
            [sys.executable, str(SCRIPT), "--root", str(library),
             "--out", str(output)], capture_output=True, text=True)

    def test_non_json_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "catalog", "Foo.lean"):
                output = root / name
                output.write_text("keep me\n", encoding="utf-8")
                result = self.run_extract(root, output)
                self.assertNotEqual(result.returncode, 0, name)
                self.assertEqual(output.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            output = root / "declarations.json"
            result = self.run_extract(root, output)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn('"foo"', output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
