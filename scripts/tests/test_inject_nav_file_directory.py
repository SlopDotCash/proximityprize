"""A docs/blueprint path left as a file must not pass nav injection.

The entry point checked ``os.path.exists`` for the docs and blueprint
directories, so a regular file at either path counted as present,
``os.walk`` yielded nothing, and the run exited 0 having injected the
nav into no page at all.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "inject_nav.py"


class FileDirectoryTests(unittest.TestCase):
    def run_script(self, base):
        return subprocess.run([sys.executable, str(SCRIPT), str(base)],
                              capture_output=True, text=True)

    def test_docs_as_file_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "docs").write_text("not a directory\n", encoding="utf-8")
            result = self.run_script(base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)

    def test_blueprint_as_file_fails_even_with_docs(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "docs").mkdir()
            (base / "docs" / "index.html").write_text(
                "<html><head></head><body><p>hi</p></body></html>",
                encoding="utf-8")
            (base / "blueprint").write_text("not a directory\n",
                                            encoding="utf-8")
            result = self.run_script(base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)


if __name__ == "__main__":
    unittest.main()
