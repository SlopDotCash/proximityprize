#!/usr/bin/env python3
"""A nav stylesheet href with dot segments is already injected.

A browser resolves ``.././global_nav.css``, ``..//global_nav.css``
and ``../docs/../global_nav.css`` to the same file as
``../global_nav.css``; comparing the raw spelling missed those and
injected a second stylesheet link into a page that already had one.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)


class InjectNavCssDotSegmentTests(unittest.TestCase):
    def _inject(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(page_html, encoding="utf-8")
            NAV.inject_nav(str(docs), str(site))
            return page.read_text(encoding="utf-8")

    def test_dot_segment_href_counts_as_injected(self):
        for href in (".././global_nav.css", "..//global_nav.css",
                     "../docs/../global_nav.css", "../%2e/global_nav.css"):
            with self.subTest(href=href):
                html = self._inject(
                    "<html><head>"
                    f'<link rel="stylesheet" href="{href}"></head><body>'
                    '<div id="arklib-global-nav"></div>API</body></html>')
                self.assertEqual(html.count("global_nav.css"), 1)

    def test_other_stylesheet_still_gets_the_link(self):
        for href in ("./global_nav.css", "../other.css",
                     "../global_nav.css/", "../global_nav.css/.",
                     "//global_nav.css"):
            with self.subTest(href=href):
                html = self._inject(
                    "<html><head>"
                    f'<link rel="stylesheet" href="{href}"></head><body>'
                    '<div id="arklib-global-nav"></div>API</body></html>')
                self.assertIn(
                    '<link rel="stylesheet" href="../global_nav.css"></head>',
                    html)


if __name__ == "__main__":
    unittest.main()
