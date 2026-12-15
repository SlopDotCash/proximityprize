"""The declaration catalog must refuse abbreviated option spellings."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/extract_declarations.py"


class ExtractDeclarationsAbbrevArgumentsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def fixture(self, directory):
        root = Path(directory) / "lean"
        root.mkdir()
        (root / "Foo.lean").write_text(
            "theorem foo : True := trivial\n", encoding="utf-8")
        return root, Path(directory) / "catalog.json"

    def test_abbreviated_options_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as directory:
            root, out = self.fixture(directory)
            for abbreviated in (
                ["--ro", str(root), "--out", str(out)],
                ["--root", str(root), "--ou", str(out)],
            ):
                with self.subTest(abbreviated=abbreviated):
                    result = self.run_script(*abbreviated)
                    self.assertEqual(result.returncode, 2,
                                     result.stdout + result.stderr)
                    self.assertFalse(out.exists())

    def test_exact_options_still_run(self):
        with tempfile.TemporaryDirectory() as directory:
            root, out = self.fixture(directory)
            result = self.run_script(
                "--root", str(root), "--out", str(out))
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertTrue(out.is_file())


if __name__ == "__main__":
    unittest.main()
