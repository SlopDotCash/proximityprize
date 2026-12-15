#!/usr/bin/env python3
"""Markup quoted inside textarea/title/template is not a real tag.

Those elements hold text (RCDATA) or inert content in a browser, so a
sample `<body>` or nav id inside one must not be taken for the real
body/nav: the nav would be injected where it never renders, or the
page skipped as already injected.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)


class InjectNavInertContentTests(unittest.TestCase):
    def _inject(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(page_html, encoding="utf-8")
            NAV.inject_nav(str(docs), str(site))
            return page.read_text(encoding="utf-8")

    def test_body_quoted_in_textarea_is_not_the_real_body(self):
        html = self._inject(
            "<html><head></head><textarea><body></textarea>"
            "<body>API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 1)

    def test_nav_id_inside_template_does_not_count_as_injected(self):
        html = self._inject(
            "<html><head></head><body>"
            '<template><div id="arklib-global-nav"></div></template>'
            "API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 2)

    def test_nav_id_inside_noscript_does_not_count_as_injected(self):
        # With scripting on, a browser reads noscript contents as text:
        # a nav quoted there never renders, so the page still needs the
        # real one instead of being skipped as already injected.
        html = self._inject(
            "<html><head></head><body>"
            '<noscript><div id="arklib-global-nav"></div></noscript>'
            "API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 2)

    def test_body_quoted_in_noscript_is_not_the_real_body(self):
        html = self._inject(
            "<html><head><noscript><body></noscript></head>"
            "<body>API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 1)

    def test_self_closing_textarea_stays_open_until_its_end_tag(self):
        html = self._inject(
            "<html><head></head><textarea/><body></textarea>"
            "<body>API</body></html>")
        self.assertLess(html.rindex("<body>"),
                        html.index('id="arklib-global-nav"'))
        self.assertEqual(html.count('id="arklib-global-nav"'), 1)


if __name__ == "__main__":
    unittest.main()
