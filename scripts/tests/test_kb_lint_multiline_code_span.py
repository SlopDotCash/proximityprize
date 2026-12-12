"""A <!-- inside a multi-line code span is literal text, not a comment.

The inline-code guard in without_fenced_blocks only looked for the
closing backticks on the same line, so a code span wrapping onto the
next line left its literal ``<!--`` to open an HTML comment that
swallowed every required heading after it.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class MultilineCodeSpanTests(unittest.TestCase):
    def test_literal_comment_opener_in_multiline_span(self):
        text = ("prose `code\n"
                "<!-- literal\n"
                "more` end\n\n"
                "## At A Glance\n")
        visible = lint.without_fenced_blocks(text)
        self.assertTrue(lint.has_required_heading(visible, "## At A Glance"))

    def test_real_comment_after_span_still_stripped(self):
        text = ("prose `code\n"
                "span` <!-- hidden\n"
                "## At A Glance\n"
                "-->\n"
                "## Source Access\n")
        visible = lint.without_fenced_blocks(text)
        self.assertFalse(lint.has_required_heading(visible, "## At A Glance"))
        self.assertTrue(lint.has_required_heading(visible, "## Source Access"))


if __name__ == "__main__":
    unittest.main()
