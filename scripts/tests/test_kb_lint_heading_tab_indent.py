"""Regression: space+tab indent is an indented code block, not a heading."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

HEADING = "## At A Glance"


class HeadingTabIndentTests(unittest.TestCase):
    def test_space_then_tab_is_code_block(self):
        # A tab advances to the next multiple of 4 columns: 1 space + tab
        # and 2 spaces + tab both reach column 4 (indented code block).
        self.assertFalse(lint.has_required_heading(" \t## At A Glance\n", HEADING))
        self.assertFalse(lint.has_required_heading("  \t## At A Glance\n", HEADING))
        self.assertFalse(lint.has_required_heading("   \t## At A Glance\n", HEADING))

    def test_up_to_three_spaces_still_heading(self):
        self.assertTrue(lint.has_required_heading("   ## At A Glance\n", HEADING))
        self.assertTrue(lint.has_required_heading("## At A Glance\n", HEADING))

    def test_four_spaces_and_tab_still_code(self):
        self.assertFalse(lint.has_required_heading("    ## At A Glance\n", HEADING))
        self.assertFalse(lint.has_required_heading("\t## At A Glance\n", HEADING))


if __name__ == "__main__":
    unittest.main()
