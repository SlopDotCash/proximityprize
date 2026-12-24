#!/usr/bin/env python3
"""revert_nav keeps a page's own non-applying global_nav.css link.

The injected link is a bare screen stylesheet. An ``alternate``,
``disabled``, print-only, or non-CSS-typed link naming global_nav.css
is the page's own markup -- inject_nav does not count it as the
injected stylesheet -- so reverting deleted a link the injection
never added.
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


class RevertNavAlternateStylesheetTests(unittest.TestCase):
    def _revert(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(page_html, encoding="utf-8")
            REVERT.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_non_applying_link_is_kept(self):
        for link in (
            '<link rel="alternate stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" disabled href="../global_nav.css">',
            '<link rel="stylesheet" media="print" href="../global_nav.css">',
            '<link rel="stylesheet" type="text/plain" '
            'href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                self.assertEqual(
                    self._revert(link + "<p>keep</p>"),
                    link + "<p>keep</p>")

    def test_injected_link_is_still_removed(self):
        for link in (
            '<link rel="stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" media="screen" href="../global_nav.css">',
            '<link rel="stylesheet" type="text/css" href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                self.assertEqual(
                    self._revert(link + "<p>keep</p>"), "<p>keep</p>")


if __name__ == "__main__":
    unittest.main()
