"""Regression tests: an indented code block is not a fenced code block.

CommonMark allows a fence to be indented by at most three spaces; four or
more (or a tab) make the line an indented code block, so the ```` ``` ````
in it opens nothing and must not hide the headings that follow. Likewise a
backtick fence's info string may not contain backticks, so
```` ```foo`bar ```` is a paragraph, not a fence opener.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from lint import has_required_heading, without_fenced_blocks


class IndentedFenceTests(unittest.TestCase):
    def test_four_space_indented_fence_opens_nothing(self):
        text = "## At A Glance\n\n    ```\n## Source Access\n"
        visible = without_fenced_blocks(text)
        self.assertTrue(has_required_heading(visible, "## Source Access"))

    def test_tab_indented_fence_opens_nothing(self):
        text = "\t```\n## Source Access\n"
        self.assertIn("## Source Access", without_fenced_blocks(text))

    def test_three_space_indented_fence_still_opens(self):
        text = "   ```\n## Hidden\n   ```\n## Source Access\n"
        visible = without_fenced_blocks(text)
        self.assertNotIn("## Hidden", visible)
        self.assertIn("## Source Access", visible)

    def test_four_space_indented_fence_does_not_close(self):
        text = "```\ncode\n    ```\n## Hidden\n```\n## Source Access\n"
        visible = without_fenced_blocks(text)
        self.assertNotIn("## Hidden", visible)
        self.assertIn("## Source Access", visible)

    def test_backtick_in_info_string_is_not_a_fence(self):
        text = "```foo`bar\n## Source Access\n"
        self.assertIn("## Source Access", without_fenced_blocks(text))
        # A tilde fence's info string may contain backticks.
        text = "~~~foo`bar\n## Hidden\n~~~\n## Source Access\n"
        visible = without_fenced_blocks(text)
        self.assertNotIn("## Hidden", visible)
        self.assertIn("## Source Access", visible)


if __name__ == "__main__":
    unittest.main()
