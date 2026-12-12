"""An HTML comment opener in an indented code block is literal text.

A page documenting the comment syntax in an indented code block
(``    <!--`` after a blank line) had every required heading after
it swallowed as comment content, the same failure the inline-code-span
handling already prevents for backtick spans.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class IndentedCodeCommentTests(unittest.TestCase):
    def test_comment_opener_in_indented_code_does_not_swallow_heading(self):
        text = "Intro.\n\n    <!-- example\n\n## At A Glance\n"
        visible = lint.without_fenced_blocks(text)
        self.assertTrue(lint.has_required_heading(visible, "## At A Glance"))

    def test_indented_code_at_file_start(self):
        text = "    <!-- example\n\n## At A Glance\n"
        visible = lint.without_fenced_blocks(text)
        self.assertTrue(lint.has_required_heading(visible, "## At A Glance"))

    def test_real_comment_still_hides_heading(self):
        text = "Intro.\n\n<!-- hidden\n\n## At A Glance\n"
        visible = lint.without_fenced_blocks(text)
        self.assertFalse(lint.has_required_heading(visible, "## At A Glance"))

    def test_indented_paragraph_continuation_comment_still_counts(self):
        # Indented code cannot interrupt a paragraph: this comment is
        # inline HTML in the paragraph, not a code block.
        text = "Intro\n    <!-- hidden\n\n## At A Glance\n"
        visible = lint.without_fenced_blocks(text)
        self.assertFalse(lint.has_required_heading(visible, "## At A Glance"))


if __name__ == "__main__":
    unittest.main()
