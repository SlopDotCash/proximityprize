"""Page-less docs/blueprint directories must not pass nav injection.

The entry point refuses a regular file at the docs/blueprint path because
``os.walk`` would yield nothing and the run would exit 0 having injected
the nav into no page. Existing but empty directories -- or directories
holding only body-less fragments -- walked just as cleanly to the same
silent no-op success.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "inject_nav.py"
PAGE = "<html><head></head><body><p>hi</p></body></html>"


class NoPagesTests(unittest.TestCase):
    def run_script(self, base):
        return subprocess.run([sys.executable, str(SCRIPT), str(base)],
                              capture_output=True, text=True)

    def test_empty_docs_directory_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "docs").mkdir()
            result = self.run_script(base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("No HTML pages", result.stderr)

    def test_body_less_fragment_only_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            docs = base / "docs"
            docs.mkdir()
            fragment = docs / "fragment.html"
            fragment.write_text("<html><head></head><!-- <body>x</body> -->"
                                "</html>", encoding="utf-8")
            result = self.run_script(base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)

    def test_empty_docs_with_blueprint_page_still_works(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "docs").mkdir()
            blueprint = base / "blueprint"
            blueprint.mkdir()
            page = blueprint / "index.html"
            page.write_text(PAGE, encoding="utf-8")
            result = self.run_script(base)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertIn("arklib-global-nav", page.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
