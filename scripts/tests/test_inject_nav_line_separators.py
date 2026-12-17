"""inject_nav offsets must survive form feeds and unicode line separators.

_InsertionPoints computed line starts with str.splitlines(), which also
breaks on \f, \u2028, \u2029, \x85, ... -- but HTMLParser.getpos()
counts only '\n' as a line break. A page containing one of those
characters before </head>/<body> shifted every insertion offset, so the
CSS link and nav were spliced into the middle of other markup (the same
bug revert_nav already documents and avoids).
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
INJECT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(INJECT)

PAGE = ("<html><head><title>t\u2028x</title>\n</head>\n"
        "<body>\f<p>hello</p></body></html>")


class InjectNavLineSeparatorTest(unittest.TestCase):
    def test_nav_and_css_land_at_the_real_tags(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            docs = base / "docs"
            docs.mkdir()
            page = docs / "index.html"
            page.write_text(PAGE, encoding="utf-8")
            INJECT.inject_nav(str(docs), str(base))
            result = page.read_text(encoding="utf-8")
            self.assertIn(
                '<link rel="stylesheet" href="../global_nav.css"></head>', result)
            self.assertIn('<body>\n<div id="arklib-global-nav">', result)
            self.assertIn("<p>hello</p>", result)


if __name__ == "__main__":
    unittest.main()
