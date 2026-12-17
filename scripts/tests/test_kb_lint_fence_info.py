"""Tests for fenced-code info strings in heading visibility."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class FenceInfoTests(unittest.TestCase):
    def test_backtick_in_backtick_fence_info_is_not_a_fence(self):
        # CommonMark: the info string of a backtick fence may not contain
        # backticks, so this line is a paragraph, not a fence opener, and
        # the heading after it is on the rendered page.
        visible = lint.without_fenced_blocks("```a`b\n## At A Glance\n")
        self.assertIn("## At A Glance", visible)

    def test_plain_backtick_fence_still_hides_headings(self):
        visible = lint.without_fenced_blocks(
            "```lean\n## At A Glance\n```\n## Source Access\n"
        )
        self.assertNotIn("## At A Glance", visible)
        self.assertIn("## Source Access", visible)

    def test_backtick_in_tilde_fence_info_still_a_fence(self):
        visible = lint.without_fenced_blocks(
            "~~~a`b\n## At A Glance\n~~~\n## Source Access\n"
        )
        self.assertNotIn("## At A Glance", visible)
        self.assertIn("## Source Access", visible)


if __name__ == "__main__":
    unittest.main()
