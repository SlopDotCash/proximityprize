#!/usr/bin/env python3
"""Nav injection must not splice the nav inside a <body> tag.

The body-tag regex stopped at the first ">", including one inside a quoted
attribute value (`<body data-note="a>b">`), inserting the nav markup inside
the tag and corrupting the page.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)


class InjectNavBodyAttributeTests(unittest.TestCase):
    def test_quoted_greater_than_in_body_attribute(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(
                '<html><head></head><body data-note="a>b">API</body></html>',
                encoding="utf-8")
            NAV.inject_nav(str(docs), str(site))
            html = page.read_text(encoding="utf-8")
            self.assertIn('<body data-note="a>b">\n<div id="arklib-global-nav">', html)
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)


if __name__ == "__main__":
    unittest.main()
