"""Page-less directories must not pass nav reversion.

``inject_nav`` refuses a page-less site tree because ``os.walk``
yields nothing there and the run would exit 0 having injected the
nav into no page. ``revert_nav`` had no such guard: pointing it at
an existing but wrong directory (an emptied site tree, the parent
of the real one) walked cleanly, reverted nothing, and exited 0
while the real pages kept their nav.
"""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "revert_nav.py"
NAV_PAGE = (
    "<html><head></head><body>"
    '<div id="arklib-global-nav"><div class="container">nav</div></div>'
    "<p>hi</p></body></html>"
)
PLAIN_PAGE = "<html><head></head><body><p>hi</p></body></html>"


class NoPagesTests(unittest.TestCase):
    def run_script(self, base):
        return subprocess.run([sys.executable, str(SCRIPT), str(base)],
                              capture_output=True, text=True)

    def test_empty_directory_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            result = self.run_script(Path(directory))
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)
            self.assertIn("No HTML pages", result.stderr)

    def test_directory_without_html_fails(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "notes.txt").write_text("not a page\n", encoding="utf-8")
            result = self.run_script(base)
            self.assertNotEqual(result.returncode, 0,
                                result.stdout + result.stderr)

    def test_nav_free_page_still_passes(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            (base / "index.html").write_text(PLAIN_PAGE, encoding="utf-8")
            result = self.run_script(base)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)

    def test_nav_page_is_still_reverted(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            page = base / "index.html"
            page.write_text(NAV_PAGE, encoding="utf-8")
            result = self.run_script(base)
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            self.assertNotIn("arklib-global-nav",
                             page.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
