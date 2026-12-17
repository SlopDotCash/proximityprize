#!/usr/bin/env python3
"""Markup quoted inside a template is not the injected nav.

Template content is inert in a browser, so a sample nav block or
stylesheet link inside one must survive a revert, exactly as
inject_nav refuses to take it for the real nav or CSS link. Deleting
it removed page content while reporting a successful revert, and an
unclosed sample inside a template failed the revert outright.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("revert_nav", ROOT / "scripts/revert_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)

REAL_NAV = ('<div id="arklib-global-nav">'
            '<div class="container">links</div></div>')


class RevertNavInertContentTests(unittest.TestCase):
    def _revert(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(page_html, encoding="utf-8")
            NAV.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_nav_quoted_in_template_survives(self):
        sample = ('<template><div id="arklib-global-nav">'
                  'sample</div></template>')
        html = self._revert(f"<html><body>{REAL_NAV}{sample}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")

    def test_css_link_quoted_in_template_survives(self):
        sample = ('<template><link rel="stylesheet" '
                  'href="../global_nav.css"></template>')
        html = self._revert(
            '<html><head><link rel="stylesheet" href="../global_nav.css">'
            f"</head><body>{sample}API</body></html>")
        self.assertEqual(
            html, f"<html><head></head><body>{sample}API</body></html>")

    def test_unclosed_sample_in_template_is_not_an_error(self):
        sample = '<template><div id="arklib-global-nav">sample</template>'
        html = self._revert(f"<html><body>{sample}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")

    def test_real_nav_after_template_quoted_in_textarea_is_removed(self):
        # RCDATA: the <template> inside the textarea is quoted text,
        # so </textarea> ends the region and the nav after it is real.
        sample = "<textarea><template></textarea>"
        html = self._revert(f"<html><body>{sample}{REAL_NAV}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")

    def test_real_nav_after_textarea_quoted_in_title_is_removed(self):
        sample = "<title>About <textarea> elements</title>"
        html = self._revert(
            f"<html><head>{sample}</head><body>{REAL_NAV}API</body></html>")
        self.assertEqual(
            html, f"<html><head>{sample}</head><body>API</body></html>")

    def test_template_inside_real_nav_does_not_end_it_early(self):
        nav = ('<div id="arklib-global-nav"><template><div>sample</div>'
               '</template><div class="container">links</div></div>')
        html = self._revert(f"<html><body>{nav}API</body></html>")
        self.assertEqual(html, "<html><body>API</body></html>")


if __name__ == "__main__":
    unittest.main()
