"""A heading inside a blockquote still exposes a GitHub anchor.

GitHub renders `> ## Quoted Heading` as a heading element with the usual
slug id, so a link to #quoted-heading works -- but markdown_anchors only
recognised headings at the start of a line, so the docs check reported
such a link as a broken anchor. The same held for a setext heading
inside a blockquote.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "docs_integrity", Path(__file__).parents[1] / "check-docs-integrity.py")
docs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(docs)


class BlockquoteHeadingAnchorTest(unittest.TestCase):
    def anchors(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "doc.md"
            path.write_text(text, encoding="utf-8")
            return docs.markdown_anchors(path)

    def test_atx_heading_in_blockquote(self):
        self.assertIn("quoted-heading",
                      self.anchors("> ## Quoted Heading\n\nbody\n"))

    def test_setext_heading_in_blockquote(self):
        self.assertIn("quoted-setext",
                      self.anchors("> Quoted Setext\n> ---\n\nbody\n"))

    def test_nested_blockquote_heading(self):
        self.assertIn("deep-heading",
                      self.anchors("> > ## Deep Heading\n"))

    def test_setext_underline_must_share_blockquote_depth(self):
        for text in ("> Title\n---\n", "Title\n> ---\n", ">> Title\n> ---\n"):
            with self.subTest(text=text):
                self.assertNotIn("title", self.anchors(text))

    def test_quoted_fence_hides_examples_without_hiding_following_headings(self):
        self.assertEqual(self.anchors(
            "> ~~~\n> ## Hidden\n> ~~~\n> ## Visible\n"), {"visible"})
        self.assertEqual(self.anchors(
            "> ~~~\n> ## Hidden\n## Outside\n"), {"outside"})

    def test_plain_headings_still_count(self):
        self.assertIn("plain-heading", self.anchors("## Plain Heading\n"))


if __name__ == "__main__":
    unittest.main()
