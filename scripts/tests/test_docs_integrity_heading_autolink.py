"""Heading slugs use the rendered text of autolinks.

GitHub slugs the rendered heading, and a CommonMark autolink
``<https://example.com/foo>`` renders as its own URL text, so the
heading anchors as ``httpsexamplecomfoo``. Stripping every ``<...>``
span as an HTML tag deleted the whole autolink: a heading that is
only an autolink slugged to nothing, and links to its real anchor
were reported as broken. Real tags still strip, keeping their text.
"""
import importlib.util
from pathlib import Path
import unittest


class HeadingAutolinkSlugTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_heading_autolink",
            Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
        self.checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.checker)

    def test_url_autolink_is_rendered_text(self):
        slug = self.checker.heading_slug
        self.assertEqual(
            slug("<https://example.com/foo>"), "httpsexamplecomfoo")
        self.assertEqual(
            slug("See <https://example.com/foo>"), "see-httpsexamplecomfoo")

    def test_email_autolink_is_rendered_text(self):
        slug = self.checker.heading_slug
        self.assertEqual(
            slug("Contact <foo@example.com>"), "contact-fooexamplecom")

    def test_real_tags_still_strip(self):
        slug = self.checker.heading_slug
        self.assertEqual(slug("<span>Foo</span> Bar"), "foo-bar")
        self.assertEqual(slug("`_Foo_` literal"), "_foo_-literal")


if __name__ == "__main__":
    unittest.main()
