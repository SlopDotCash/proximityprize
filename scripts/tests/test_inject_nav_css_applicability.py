"""A nav stylesheet that does not apply on screen is not already injected.

A ``media="print"``, ``disabled`` or ``alternate stylesheet`` link to
``global_nav.css`` counted as the injected stylesheet, so a page whose nav
was present was skipped and the nav rendered unstyled on screen.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)


class InjectNavCssApplicabilityTests(unittest.TestCase):
    def _inject(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(page_html, encoding="utf-8")
            NAV.inject_nav(str(docs), str(site))
            return page.read_text(encoding="utf-8")

    def test_non_applying_stylesheet_does_not_count(self):
        for link in (
            '<link rel="stylesheet" media="print" href="../global_nav.css">',
            '<link rel="stylesheet" disabled href="../global_nav.css">',
            '<link rel="alternate stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" media="not screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="only print" href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                html = self._inject(
                    f"<html><head>{link}</head><body>"
                    '<div id="arklib-global-nav"></div>API</body></html>')
                self.assertIn(
                    '<link rel="stylesheet" href="../global_nav.css"></head>', html)

    def test_applying_stylesheet_still_counts(self):
        for link in (
            '<link rel="stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" media="screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="print, screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="only screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="only screen and (max-width: 600px)" '
            'href="../global_nav.css">',
            '<link rel="stylesheet" media="not print" href="../global_nav.css">',
            '<link rel="stylesheet" media="screen\tand (max-width: 600px)" '
            'href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                html = self._inject(
                    f"<html><head>{link}</head><body>"
                    '<div id="arklib-global-nav"></div>API</body></html>')
                self.assertEqual(html.count("global_nav.css"), 1)


if __name__ == "__main__":
    unittest.main()
