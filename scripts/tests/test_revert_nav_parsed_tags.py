#!/usr/bin/env python3
"""revert_nav must remove parsed nav/CSS tags, not substring matches.

inject_nav detects an already-injected page with an HTML parser, but
revert_nav still searched raw text: a nav block quoted inside an HTML
comment or a script string made it fail (or delete real markup up to a
later ``</div>``), while a real nav/CSS link written with single quotes
or reordered attributes was left behind with a success exit.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location(
    "revert_nav", ROOT / "scripts/revert_nav.py")
REVERT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REVERT)


class RevertNavParsedTagsTests(unittest.TestCase):
    def revert(self, html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(html, encoding="utf-8")
            REVERT.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_nav_quoted_in_comment_is_kept(self):
        html = ('<!-- sample: <div id="arklib-global-nav"> -->'
                '<div>real content</div>tail')
        self.assertEqual(self.revert(html), html)

    def test_nav_quoted_in_script_is_kept(self):
        html = ("<script>var s = '<div id=\"arklib-global-nav\">';</script>"
                "<div>real</div>tail")
        self.assertEqual(self.revert(html), html)

    def test_css_link_quoted_in_comment_is_kept(self):
        html = '<!-- <link rel="stylesheet" href="global_nav.css"> -->keep'
        self.assertEqual(self.revert(html), html)

    def test_single_quoted_nav_and_css_are_removed(self):
        html = ("<link rel='stylesheet' href='../global_nav.css'>"
                "<div id='arklib-global-nav'><div>nav</div></div>keep")
        self.assertEqual(self.revert(html), "keep")

    def test_reordered_css_attributes_are_removed(self):
        html = '<link href="global_nav.css" rel="stylesheet">keep'
        self.assertEqual(self.revert(html), "keep")

    def test_unrelated_stylesheet_is_kept(self):
        html = '<link rel="stylesheet" href="site.css">keep'
        self.assertEqual(self.revert(html), html)

    def test_non_newline_line_breaks_before_nav_are_kept(self):
        for prefix in ("a\fb\n", "a\u2028b\n", "x\u2029\x85\vy\n"):
            with self.subTest(prefix=prefix):
                html = (prefix + '<div id="arklib-global-nav">nav</div>'
                        "keep")
                self.assertEqual(self.revert(html), prefix + "keep")


if __name__ == "__main__":
    unittest.main()
