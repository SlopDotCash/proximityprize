"""Regression: `<!--` inside an inline code span opens no HTML comment."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class InlineCodeCommentTests(unittest.TestCase):
    def test_inline_code_opener_keeps_following_heading(self):
        text = "Use `<!--` to open a comment.\n## At A Glance\n"
        self.assertTrue(lint.has_required_heading(
            lint.without_fenced_blocks(text), "## At A Glance"))

    def test_inline_code_full_comment_preserved(self):
        visible = lint.without_fenced_blocks(
            "Write `<!-- x -->` literally.\n## At A Glance\n")
        self.assertIn("<!-- x -->", visible)

    def test_double_backtick_span(self):
        text = "``a `<!--` b``\n## At A Glance\n"
        self.assertIn("## At A Glance", lint.without_fenced_blocks(text))

    def test_real_comment_after_code_span_still_stripped(self):
        text = "`code` <!-- ## Hidden -->\n## At A Glance\n"
        visible = lint.without_fenced_blocks(text)
        self.assertNotIn("Hidden", visible)
        self.assertIn("## At A Glance", visible)

    def test_unmatched_backtick_comment_still_stripped(self):
        text = "a ` b <!-- ## Hidden -->\n## At A Glance\n"
        self.assertNotIn("Hidden", lint.without_fenced_blocks(text))

    def test_real_multiline_comment_still_hides(self):
        text = "<!--\n## Hidden\n-->\n## At A Glance\n"
        visible = lint.without_fenced_blocks(text)
        self.assertNotIn("Hidden", visible)
        self.assertIn("## At A Glance", visible)


if __name__ == "__main__":
    unittest.main()
