#!/usr/bin/env python3
"""Markup quoted inside xmp/plaintext raw text is not the injected nav.

xmp and plaintext are raw-text elements: a browser renders their
contents as text, so a sample nav block, body tag or stylesheet link
quoted inside one is not a tag. inject_nav took such a sample for the
real nav/body (skipping the page or injecting where it never
renders) and revert_nav deleted the sample as if it were the
injected nav, both while reporting success. Inside raw text nothing
nests either: a second <xmp> there is text, so the first </xmp>
still ends the region and markup after it is real again.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]


def load(name):
    spec = importlib.util.spec_from_file_location(
        name, ROOT / "scripts" / f"{name}.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


INJECT = load("inject_nav")
REVERT = load("revert_nav")

REAL_NAV = ('<div id="arklib-global-nav">'
            '<div class="container">links</div></div>')


class NavRawTextTests(unittest.TestCase):
    def _revert(self, page_html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(page_html, encoding="utf-8")
            REVERT.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_nav_quoted_in_xmp_survives_revert(self):
        sample = f"<xmp>{REAL_NAV}</xmp>"
        html = self._revert(f"<html><body>{REAL_NAV}{sample}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")

    def test_nav_after_nested_xmp_text_is_real(self):
        # The inner <xmp> is raw text, so the first </xmp> ends the
        # region and the nav after it is the real injected one.
        sample = "<xmp>quoted <xmp> sample</xmp>"
        html = self._revert(f"<html><body>{sample}{REAL_NAV}API</body></html>")
        self.assertEqual(html, f"<html><body>{sample}API</body></html>")

    def test_nav_quoted_in_plaintext_survives_revert(self):
        sample = f"<plaintext>{REAL_NAV}"
        html = self._revert(f"<html><body>API{sample}</body></html>")
        self.assertEqual(html, f"<html><body>API{sample}</body></html>")

    def test_xmp_sample_is_not_the_injected_nav_or_body(self):
        sample = f"<xmp><body>{REAL_NAV}</xmp>"
        page = f"<html><head></head><body>{sample}API</body></html>"
        points = INJECT._InsertionPoints(page, "../global_nav.css")
        self.assertFalse(points.has_nav)
        self.assertEqual(page[points.body_open_end:points.body_open_end + 5],
                         "<xmp>")


if __name__ == "__main__":
    unittest.main()
