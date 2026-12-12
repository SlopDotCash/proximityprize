#!/usr/bin/env python3
"""A head-less page that already has the nav must still get its CSS link.

inject_nav prepends the stylesheet link to the nav markup when there is
no </head> to insert it before -- but only on the branch that inserts a
new nav. A page whose nav is already present (and which has no </head>
and no stylesheet link) fell through with no edits at all and reported
success, leaving the nav permanently unstyled.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)


class InjectNavCssWithoutHeadTests(unittest.TestCase):
    def test_existing_nav_headless_page_gets_css(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            page = docs / "index.html"
            page.write_text(
                '<html><body><div id="arklib-global-nav">x</div>'
                'API</body></html>',
                encoding="utf-8")
            NAV.inject_nav(str(docs), str(site))
            html = page.read_text(encoding="utf-8")
            self.assertIn(
                '<link rel="stylesheet" href="../global_nav.css">', html)
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)


if __name__ == "__main__":
    unittest.main()
