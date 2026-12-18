#!/usr/bin/env python3
"""revert_nav must keep non-screen global_nav.css links it never injected.

inject_nav inserts a plain screen stylesheet and does not count an
alternate, disabled, or ``media="print"`` link to ``global_nav.css`` as
already injected. Revert deleted those links anyway, removing a page's
own markup while reporting success.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("revert_nav", ROOT / "scripts/revert_nav.py")
REVERT = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(REVERT)


class RevertNavCssApplicabilityTests(unittest.TestCase):
    def _revert(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(page_html, encoding="utf-8")
            REVERT.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_non_applying_stylesheet_is_kept(self):
        for link in (
            '<link rel="alternate stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" media="print" href="../global_nav.css">',
            '<link rel="stylesheet" disabled href="../global_nav.css">',
            '<link rel="stylesheet" media="not screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="only print" href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                self.assertEqual(
                    self._revert(link + "<p>keep</p>"), link + "<p>keep</p>")

    def test_applying_stylesheet_is_removed(self):
        for link in (
            '<link rel="stylesheet" href="../global_nav.css">',
            '<link rel="stylesheet" media="screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="print, screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="only screen" href="../global_nav.css">',
            '<link rel="stylesheet" media="not print" href="../global_nav.css">',
        ):
            with self.subTest(link=link):
                self.assertEqual(self._revert(link + "<p>keep</p>"), "<p>keep</p>")


if __name__ == "__main__":
    unittest.main()
