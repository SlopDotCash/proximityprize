"""Setext anchors must slug the whole paragraph, and only a paragraph.

A multi-line paragraph underlined with ``===`` is one heading on GitHub
(``Foo`` / ``bar`` anchors as ``#foo-bar``), but only its last line was
slugged, so the real anchor was reported broken and ``#bar`` accepted.
Conversely ``- item`` followed by ``---`` is a list and a thematic break,
not a heading, yet an ``--item`` anchor was invented.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "check_docs_integrity",
    Path(__file__).resolve().parents[1] / "check-docs-integrity.py")
docs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(docs)


class DocsIntegritySetextParagraphTests(unittest.TestCase):
    def anchors(self, text):
        with tempfile.TemporaryDirectory() as directory:
            guide = Path(directory) / "guide.md"
            guide.write_text(text, encoding="utf-8")
            return docs.markdown_anchors(guide)

    def test_multiline_paragraph_is_one_setext_heading(self):
        self.assertEqual(
            self.anchors("Foo\nbar\n===\n\nSingle\n---\n"),
            {"foo-bar", "single"})

    def test_list_item_before_thematic_break_is_not_a_heading(self):
        self.assertEqual(self.anchors("- item\n---\n"), set())


if __name__ == "__main__":
    unittest.main()
