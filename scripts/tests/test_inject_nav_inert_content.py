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

    def test_template_quoted_in_textarea_does_not_swallow_real_body(self):
        # RCDATA: the <template> inside the textarea is quoted text,
        # so </textarea> ends the region and the body after it is real.
        html = self._inject(
            "<html><head></head><textarea><template></textarea>"
            "<body>API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 1)

    def test_textarea_quoted_in_title_does_not_swallow_real_body(self):
        html = self._inject(
            "<html><head><title>About <textarea> elements</title></head>"
            "<body>API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 1)

    def test_inert_elements_still_nest_inside_template(self):
        # Template content is parsed as markup: a textarea nested in
        # one really is RCDATA, so the </template> quoted inside it
        # does not end the template, and the nav sample after it is
        # still inert.
        html = self._inject(
            "<html><head></head><body>"
            "<template><textarea></template></textarea>"
            '<div id="arklib-global-nav"></div></template>'
            "API</body></html>")
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)
        self.assertEqual(html.count('id="arklib-global-nav"'), 2)

    def test_self_closing_textarea_stays_open_until_its_end_tag(self):
        html = self._inject(
            "<html><head></head><textarea/><body></textarea>"
            "<body>API</body></html>")
        self.assertLess(html.rindex("<body>"),
                        html.index('id="arklib-global-nav"'))
        self.assertEqual(html.count('id="arklib-global-nav"'), 1)


if __name__ == "__main__":
    unittest.main()
