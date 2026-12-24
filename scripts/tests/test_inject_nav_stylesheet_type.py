"""A non-CSS link type is not the injected nav stylesheet.

A browser does not fetch a ``rel="stylesheet"`` link whose ``type`` is
not a CSS MIME type, so ``type="text/plain"`` on the global_nav.css
href left the nav unstyled -- but it counted as the already-injected
stylesheet and the page was skipped.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location(
    "inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)


class InjectNavStylesheetTypeTests(unittest.TestCase):
    def _inject(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(page_html, encoding="utf-8")
            NAV.inject_nav(str(docs), str(site))
            return page.read_text(encoding="utf-8")

    def test_non_css_type_does_not_count(self):
        for link in (
            '<link rel="stylesheet" type="text/plain" href="../global_nav.css">',
            '<link rel="stylesheet" type="text/html" href="../global_nav.css">',
            '<link rel="stylesheet" type="application/json" '
            'href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                html = self._inject(
                    f"<html><head>{link}</head><body>"
                    '<div id="arklib-global-nav"></div>API</body></html>')
                self.assertIn(
                    '<link rel="stylesheet" href="../global_nav.css"></head>',
                    html)

    def test_css_type_still_counts(self):
        for link in (
            '<link rel="stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" type="text/css" href="../global_nav.css">',
            '<link rel="stylesheet" type="TEXT/CSS" href="../global_nav.css">',
            '<link rel="stylesheet" type="text/css; charset=utf-8" '
            'href="../global_nav.css">',
            '<link rel="stylesheet" type="" href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                html = self._inject(
                    f"<html><head>{link}</head><body>"
                    '<div id="arklib-global-nav"></div>API</body></html>')
                self.assertEqual(html.count("global_nav.css"), 1)


if __name__ == "__main__":
    unittest.main()
