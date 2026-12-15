# Copyright (c) 2026 nubs. All rights reserved.
# Released under the MIT and Apache 2.0 licenses as described in
# LICENSE-MIT and LICENSE.
# Authors: nubs (with Codex assistance)
"""Check navigation against the assembled public site, independently of source layout."""
import importlib.util
from html.parser import HTMLParser
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from urllib.parse import urlsplit


ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("inject_nav", ROOT / "scripts/inject_nav.py")
NAV = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(NAV)
REVERT_SPEC = importlib.util.spec_from_file_location("revert_nav", ROOT / "scripts/revert_nav.py")
REVERT = importlib.util.module_from_spec(REVERT_SPEC)
REVERT_SPEC.loader.exec_module(REVERT)


class Links(HTMLParser):
    def __init__(self, html):
        super().__init__()
        self.hrefs = []
        self.feed(html)

    def handle_starttag(self, tag, attrs):
        self.hrefs.extend(value for name, value in attrs if name == "href")


class WebNavigationTests(unittest.TestCase):
    def fixture(self, directory):
        site = Path(directory) / "site"
        shutil.copytree(ROOT / "website/library", site)
        for name in ("docs/index.html", "blueprint/index.html", "blueprint.pdf"):
            path = site / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("placeholder")
        return site

    def assert_local_links_exist(self, html, current):
        for href in Links(html).hrefs:
            url = urlsplit(href)
            if url.scheme or url.netloc or not url.path:
                continue
            self.assertTrue((current.parent / url.path).exists(), href)

    def test_authored_homepage_uses_public_output_paths(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            homepage = site / "index.html"
            html = homepage.read_text()
            self.assert_local_links_exist(html, homepage)
            self.assertIn("https://github.com/SlopDotCash/proximityprize", Links(html).hrefs)

    def test_nested_document_navigation_resolves_and_is_idempotent(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/ArkLib/Basic.html"
            document.parent.mkdir(parents=True)
            document.write_text('<html><head></head><body class="docs">API</body></html>')
            NAV.inject_nav(str(site), str(site))
            html = document.read_text()
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)
            self.assert_local_links_exist(html, document)
            self.assertIn("https://github.com/SlopDotCash/proximityprize", Links(html).hrefs)
            NAV.inject_nav(str(site), str(site))
            self.assertEqual(document.read_text(), html)

    def test_uppercase_head_and_body_get_styled_nav_once(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/Upper.html"
            document.write_text("<HTML><HEAD></HEAD><BODY>API</BODY></HTML>")
            NAV.inject_nav(str(site), str(site))
            html = document.read_text()
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)
            self.assertEqual(html.count("global_nav.css"), 1)
            NAV.inject_nav(str(site), str(site))
            self.assertEqual(document.read_text(), html)

    def test_comment_sample_tags_do_not_capture_the_nav(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/commented.html"
            comment = "<!-- sample: <body>old</body> </head> -->"
            document.write_text(
                comment + "<html><head></head><body>real</body></html>")
            NAV.inject_nav(str(site), str(site))
            html = document.read_text()
            # The comment is untouched; nav and CSS land in the real page.
            self.assertTrue(html.startswith(comment))
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)
            self.assertGreater(html.index('id="arklib-global-nav"'),
                               len(comment))
            self.assertLess(html.index('id="arklib-global-nav"'),
                            html.index("real</body>"))
            self.assertEqual(html.count("global_nav.css"), 1)
            self.assertLess(html.index("global_nav.css"),
                            html.rindex("</head>"))
            NAV.inject_nav(str(site), str(site))
            self.assertEqual(document.read_text(), html)

    def test_comment_sample_nav_and_css_do_not_skip_the_page(self):
        # Substring has_nav/has_css checks treated a comment quoting the
        # injected markup as an already-injected page, so the real page
        # never got a nav.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            document = docs / "page.html"
            comment = ('<!-- sample: <div id="arklib-global-nav"></div> '
                       '<link rel="stylesheet" href="../global_nav.css"> -->')
            document.write_text(
                comment + "<html><head></head><body>real</body></html>")
            NAV.inject_nav(str(docs), str(site))
            html = document.read_text()
            self.assertTrue(html.startswith(comment))
            self.assertGreater(html.rindex('id="arklib-global-nav"'),
                               html.index("<body>"))
            self.assertGreater(html.rindex("global_nav.css"), len(comment))
            self.assertLess(html.rindex("global_nav.css"),
                            html.index("</head>"))
            NAV.inject_nav(str(docs), str(site))
            self.assertEqual(document.read_text(), html)

    def test_xmp_sample_markup_does_not_capture_or_skip_the_nav(self):
        # <xmp> shows markup as raw text: a sample <body>, nav block
        # and CSS link quoted inside it are not tags. Treating them
        # as real captured the injection into the sample (or counted
        # the page as already injected) and left the real page
        # without a nav on a success exit.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            document = docs / "page.html"
            sample = ('<xmp><body><div id="arklib-global-nav"></div>'
                      '<link rel="stylesheet" href="../global_nav.css">'
                      '</body></xmp>')
            document.write_text(
                sample + "<html><head></head><body>real</body></html>")
            NAV.inject_nav(str(docs), str(site))
            html = document.read_text()
            self.assertTrue(html.startswith(sample))
            self.assertGreater(html.rindex('id="arklib-global-nav"'),
                               html.rindex("<body>"))
            self.assertGreater(html.rindex("global_nav.css"), len(sample))
            self.assertLess(html.rindex("global_nav.css"),
                            html.index("</head>"))
            NAV.inject_nav(str(docs), str(site))
            self.assertEqual(document.read_text(), html)

    def test_body_only_after_plaintext_is_left_unchanged(self):
        # <plaintext> turns the rest of the document into text, so a
        # <body> after it (even after a literal </plaintext>) is not
        # a tag and there is nothing to inject into.
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/plain.html"
            original = ("<html><head></head><plaintext>sample "
                        "</plaintext><body>x</body></html>")
            document.write_text(original)
            NAV.inject_nav(str(site), str(site))
            self.assertEqual(document.read_text(), original)

    def test_real_nav_and_css_with_other_quoting_are_not_duplicated(self):
        # A real nav/CSS link written with single quotes or reordered
        # attributes missed the exact-substring checks and was duplicated.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            document = docs / "page.html"
            original = ("<html><head>"
                        "<link href='../global_nav.css' rel='stylesheet'>"
                        "</head><body>"
                        "<div id='arklib-global-nav'>nav</div>real"
                        "</body></html>")
            document.write_text(original)
            NAV.inject_nav(str(docs), str(site))
            self.assertEqual(document.read_text(), original)

    def test_body_only_inside_a_comment_is_left_unchanged(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/fragment.html"
            original = "<html><head></head><!-- <body>x</body> --></html>"
            document.write_text(original)
            NAV.inject_nav(str(site), str(site))
            self.assertEqual(document.read_text(), original)

    def test_body_attribute_containing_gt_keeps_nav_outside_the_tag(self):
        # A quoted attribute value may contain ">"; matching the body tag
        # up to the first ">" injected the nav inside the attribute and
        # broke the tag.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            document = docs / "page.html"
            document.write_text(
                '<html><head></head>'
                '<body data-note="a>b" data-other=\'c>d\'>API</body></html>')
            NAV.inject_nav(str(docs), str(site))
            html = document.read_text()
            self.assertIn('<body data-note="a>b" data-other=\'c>d\'>', html)
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)
            self.assertGreater(html.index('id="arklib-global-nav"'),
                               html.index("data-other"))
            NAV.inject_nav(str(docs), str(site))
            self.assertEqual(document.read_text(), html)

    def test_bodyless_fragment_is_left_unchanged(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/fragment.html"
            original = "<html><head></head><p>fragment</p></html>"
            document.write_text(original)
            NAV.inject_nav(str(site), str(site))
            NAV.inject_nav(str(site), str(site))
            self.assertEqual(document.read_text(), original)

    def test_navigation_injects_one_css_link_for_uppercase_head_and_script_text(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            document = site / "docs/ArkLib/Basic.html"
            document.parent.mkdir(parents=True)
            document.write_text(
                '<HTML><HEAD></HEAD><BODY>'
                '<script>var sample = "</head>";</script>'
                '</BODY></HTML>')
            NAV.inject_nav(str(site), str(site))
            html = document.read_text()
            self.assertEqual(html.count("global_nav.css"), 1)
            self.assertEqual(html.count('id="arklib-global-nav"'), 1)
            self.assertIn('var sample = "</head>";', html)

    def test_unreadable_page_fails_injection_after_processing_others(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory) / "site"
            docs = site / "docs"
            docs.mkdir(parents=True)
            (docs / "bad.html").write_bytes(b"\xff<html><head></head><body>bad</body></html>")
            good = docs / "good.html"
            good.write_text("<html><head></head><body>good</body></html>")
            with self.assertRaises(RuntimeError):
                NAV.inject_nav(str(docs), str(site))
            self.assertIn('id="arklib-global-nav"', good.read_text())

    def test_navigation_does_not_rewrite_symlinked_html(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            outside = Path(directory) / "outside.html"
            original = "<html><head></head><body>outside</body></html>"
            outside.write_text(original)
            (site / "docs/linked.html").symlink_to(outside)
            with self.assertRaisesRegex(RuntimeError, "Refusing symlinked page"):
                NAV.inject_nav(str(site), str(site))
            self.assertEqual(outside.read_text(), original)

    def test_revert_navigation_does_not_rewrite_symlinked_html(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            outside = Path(directory) / "outside.html"
            original = '<div id="arklib-global-nav"><div>nav</div></div>outside'
            outside.write_text(original)
            (site / "docs/linked.html").symlink_to(outside)
            with self.assertRaisesRegex(RuntimeError, "Refusing symlinked page"):
                REVERT.revert_nav(str(site))
            self.assertEqual(outside.read_text(), original)

    def test_public_helpers_refuse_symlinked_roots_before_walking(self):
        with tempfile.TemporaryDirectory() as directory:
            site = self.fixture(directory)
            link = site.parent / "linked"
            link.symlink_to(site, target_is_directory=True)
            page = site / "docs" / "index.html"
            for suffix in ("", "/", "/."):
                target = str(link) + suffix
                with self.subTest(target=target):
                    original = "<html><head></head><body>outside</body></html>"
                    page.write_text(original)
                    with self.assertRaisesRegex(RuntimeError, "symlinked directory"):
                        NAV.inject_nav(target, target)
                    self.assertEqual(page.read_text(), original)
                    original = '<div id="arklib-global-nav">nav</div>outside'
                    page.write_text(original)
                    with self.assertRaisesRegex(RuntimeError, "symlinked directory"):
                        REVERT.revert_nav(target)
                    self.assertEqual(page.read_text(), original)

    def test_revert_removes_every_nav_block(self):
        # The CSS-link removal is global, so removing only the first nav
        # block left a second, unstyled copy behind. A "<divx>" element
        # inside a block is not a nested div and must not unbalance it.
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory)
            page = site / "page.html"
            page.write_text(
                '<link rel="stylesheet" href="global_nav.css">'
                '<div id="arklib-global-nav"><div>x</div></div>keep'
                '<div id="arklib-global-nav"><divx>y</divx></div>end')
            REVERT.revert_nav(str(site))
            self.assertEqual(page.read_text(), "keepend")

    def test_revert_fails_when_a_page_cannot_be_processed(self):
        with tempfile.TemporaryDirectory() as directory:
            site = Path(directory)
            good = site / "good.html"
            good.write_text(
                '<link rel="stylesheet" href="global_nav.css">'
                '<div id="arklib-global-nav"><div>x</div></div>keep')
            (site / "bad.html").write_bytes(b"\xff\xfe<html>")
            with self.assertRaises(RuntimeError):
                REVERT.revert_nav(str(site))
            # The remaining pages are still reverted before failing.
            self.assertEqual(good.read_text(), "keep")

    def test_revert_fails_for_a_missing_target_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(ROOT / "scripts/revert_nav.py"),
                 str(Path(directory) / "missing")],
                capture_output=True, text=True)
            self.assertEqual(result.returncode, 1)


if __name__ == "__main__":
    unittest.main()
