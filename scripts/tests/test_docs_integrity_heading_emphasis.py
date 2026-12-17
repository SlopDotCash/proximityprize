"""Heading slugs use the rendered text of emphasis and reference links.

GitHub slugs the rendered heading: ``_Foo_`` and ``__Bar__`` render as
``Foo``/``Bar`` and a reference link or image ``[Foo][ref]`` renders
as ``Foo``, so those headings anchor as ``foo-and-bar`` / ``foo-guide``.
Keeping the delimiters and the reference label invented anchors
(``_foo_-and-__bar__``, ``fooref-guide``) and reported links to the
real anchors as broken. A snake_case word and a code span keep their
underscores, as they render literally.
"""
import importlib.util
from pathlib import Path
import unittest


class HeadingEmphasisSlugTests(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location(
            "docs_integrity_heading_emphasis",
            Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
        self.checker = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.checker)

    def test_underscore_emphasis_is_rendered_text(self):
        slug = self.checker.heading_slug
        self.assertEqual(slug("_Foo_ and __Bar__"), "foo-and-bar")
        self.assertEqual(slug("_em_phasis_ end"), "em_phasis-end")
        self.assertEqual(slug("snake_case _em_ end"), "snake_case-em-end")

    def test_reference_link_and_image_are_rendered_text(self):
        slug = self.checker.heading_slug
        self.assertEqual(slug("[Foo][ref] guide"), "foo-guide")
        self.assertEqual(slug("![alt][ref] guide"), "alt-guide")
        self.assertEqual(slug("[Foo][] collapsed"), "foo-collapsed")

    def test_literal_underscores_survive(self):
        slug = self.checker.heading_slug
        self.assertEqual(slug("foo_bar baz"), "foo_bar-baz")
        self.assertEqual(slug("`_Foo_` literal"), "_foo_-literal")


if __name__ == "__main__":
    unittest.main()
