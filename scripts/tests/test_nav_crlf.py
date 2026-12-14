"""inject_nav/revert_nav must not rewrite a CRLF page's line endings.

Both scripts read pages with the default universal-newline mode, which
translates every CRLF (and lone CR) to LF in memory; the write-back then
rewrote the whole page with LF endings even though only the nav block
changed -- and revert_nav rewrites every page, so even a page with no
nav to remove came back with different bytes. Reading and writing with
newline="" preserves the page's own endings outside the nav edits.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def load(name):
    spec = importlib.util.spec_from_file_location(
        name, ROOT / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INJECT = load("inject_nav")
REVERT = load("revert_nav")

PAGE = (b"<html>\r\n<head><title>t</title></head>\r\n"
        b"<body>\r\n<p>hello</p>\r\n</body>\r\n</html>\r\n")

INJECTED = (b"<html>\r\n<head>"
            b'<link rel="stylesheet" href="../global_nav.css"></head>\r\n'
            b'<body>\n<div id="arklib-global-nav">nav</div>\r\n'
            b"<p>hello</p>\r\n</body>\r\n</html>\r\n")


class NavCrlfTest(unittest.TestCase):
    def test_inject_preserves_crlf_outside_the_nav(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            docs = base / "docs"
            docs.mkdir()
            page = docs / "index.html"
            page.write_bytes(PAGE)
            INJECT.inject_nav(str(docs), str(base))
            result = page.read_bytes()
            self.assertIn(b"arklib-global-nav", result)
            self.assertEqual(result.count(b"\r\n"), PAGE.count(b"\r\n"))
            self.assertIn(b"<p>hello</p>\r\n", result)

    def test_revert_preserves_crlf_outside_the_nav(self):
        with tempfile.TemporaryDirectory() as directory:
            docs = Path(directory)
            page = docs / "index.html"
            page.write_bytes(INJECTED)
            REVERT.revert_nav(str(docs))
            result = page.read_bytes()
            self.assertNotIn(b"arklib-global-nav", result)
            self.assertNotIn(b"global_nav.css", result)
            self.assertEqual(result.count(b"\r\n"), INJECTED.count(b"\r\n"))
            self.assertIn(b"<p>hello</p>\r\n", result)

    def test_revert_leaves_a_navless_crlf_page_byte_identical(self):
        with tempfile.TemporaryDirectory() as directory:
            docs = Path(directory)
            page = docs / "index.html"
            page.write_bytes(PAGE)
            REVERT.revert_nav(str(docs))
            self.assertEqual(page.read_bytes(), PAGE)


if __name__ == "__main__":
    unittest.main()
