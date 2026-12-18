#!/usr/bin/env python3
"""A self-closing raw-text element still swallows markup as text.

HTML ignores the slash on <script/>, <style/>, <xmp/> and the other
raw-text elements (and on <plaintext/>): everything up to the matching
end tag is text in a browser, exactly as with a plain <script>. The
parser only enters CDATA mode for a plain start tag, so a sample nav
or stylesheet link quoted after <script/> was taken for the real one:
inject_nav skipped the page as already injected, and revert_nav
deleted the quoted sample while reporting a successful revert.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def _load(name):
    spec = importlib.util.spec_from_file_location(
        name, ROOT / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INJECT = _load("inject_nav")
REVERT = _load("revert_nav")

REAL_NAV = ('<div id="arklib-global-nav">'
            '<div class="container">links</div></div>')


class SelfClosingRawTextTests(unittest.TestCase):
    def _inject(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(page_html, encoding="utf-8")
            INJECT.inject_nav(str(docs), str(site))
            return page.read_text(encoding="utf-8")

    def _revert(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(page_html, encoding="utf-8")
            REVERT.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_nav_quoted_after_self_closing_script_is_not_injected(self):
        html = self._inject(
            "<html><head></head><body>"
            '<script/><div id="arklib-global-nav">sample</div></script>'
            "API</body></html>")
        # The quoted sample stays, and the real nav is still injected.
        self.assertEqual(html.count('id="arklib-global-nav"'), 2)
        self.assertIn("<body>\n<div id=\"arklib-global-nav\">", html)

    def test_nav_quoted_after_self_closing_script_survives_revert(self):
        sample = ('<script/><div id="arklib-global-nav">'
                  'sample</div></script>')
        html = self._revert(f"<html><body>{REAL_NAV}{sample}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")

    def test_css_link_quoted_after_self_closing_style_survives_revert(self):
        sample = ('<style/><link rel="stylesheet" '
                  'href="../global_nav.css"></style>')
        html = self._revert(
            '<html><head><link rel="stylesheet" href="../global_nav.css">'
            f"</head><body>{sample}API</body></html>")
        self.assertEqual(
            html, f"<html><head></head><body>{sample}API</body></html>")

    def test_nav_quoted_after_self_closing_xmp_survives_revert(self):
        sample = ('<xmp/><div id="arklib-global-nav">'
                  'sample</div></xmp>')
        html = self._revert(f"<html><body>{REAL_NAV}{sample}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")


if __name__ == "__main__":
    unittest.main()
