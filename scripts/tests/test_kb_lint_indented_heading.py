"""An indented code block must not satisfy a required heading.

``has_required_heading`` stripped all leading whitespace, so a
four-space indented ``## At A Glance`` — an indented code block in
CommonMark, not a heading — satisfied the required-section check for
a page that renders without that section.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class IndentedHeadingTests(unittest.TestCase):
    def test_four_space_indented_heading_does_not_count(self):
        self.assertFalse(lint.has_required_heading(
            "    ## At A Glance\n", "## At A Glance"))
        self.assertFalse(lint.has_required_heading(
            "\t## At A Glance\n", "## At A Glance"))

    def test_up_to_three_spaces_still_counts(self):
        self.assertTrue(lint.has_required_heading(
            "## At A Glance\n", "## At A Glance"))
        self.assertTrue(lint.has_required_heading(
            "   ## At A Glance ##\n", "## At A Glance"))


if __name__ == "__main__":
    unittest.main()
