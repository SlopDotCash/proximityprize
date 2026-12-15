#!/usr/bin/env python3
"""revert_nav must not delete markup quoted in textarea/title/template.

inject_nav already treats those elements' contents as text or inert
when detecting an injected page, but revert_nav did not: a sample nav
block or CSS link quoted inside one was removed as if it were the
real injected markup, and an unclosed sample failed the revert.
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


class RevertNavInertContentTests(unittest.TestCase):
    def revert(self, html):
        with tempfile.TemporaryDirectory() as directory:
            page = Path(directory) / "index.html"
            page.write_text(html, encoding="utf-8")
            REVERT.revert_nav(directory)
            return page.read_text(encoding="utf-8")

    def test_nav_quoted_in_textarea_title_and_template_is_kept(self):
        for element in ("textarea", "title", "template"):
            with self.subTest(element=element):
                html = (f"<{element}>"
                        '<div id="arklib-global-nav">sample</div>'
                        f"</{element}>keep")
                self.assertEqual(self.revert(html), html)

    def test_css_link_quoted_in_template_is_kept(self):
        html = ('<template><link rel="stylesheet" '
                'href="global_nav.css"></template>keep')
        self.assertEqual(self.revert(html), html)

    def test_self_closing_textarea_stays_open_until_its_end_tag(self):
        html = ('<textarea/><div id="arklib-global-nav">sample</div>'
                "</textarea>keep")
        self.assertEqual(self.revert(html), html)

    def test_real_nav_after_a_textarea_is_still_removed(self):
        html = ('<textarea>sample</textarea>'
                '<div id="arklib-global-nav">nav</div>keep')
        self.assertEqual(self.revert(html),
                         "<textarea>sample</textarea>keep")


if __name__ == "__main__":
    unittest.main()
