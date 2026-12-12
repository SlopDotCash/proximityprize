#!/usr/bin/env python3
"""A required heading inside an HTML comment is not a heading on the page.

`without_fenced_blocks` strips fenced code before the required-heading
check, but an HTML comment quoting the heading still satisfied it: a
paper page whose only `## At A Glance` sits inside `<!-- ... -->` passed
lint while the rendered page has no such section. An unterminated HTML
comment hides the rest of the file, as it does when rendered.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
from lint import has_required_heading, without_fenced_blocks


class HtmlCommentHeadingTests(unittest.TestCase):
    def visible(self, text):
        return without_fenced_blocks(text)

    def test_heading_in_html_comment_does_not_count(self):
        text = "<!--\n## At A Glance\n-->\nBody.\n"
        self.assertFalse(
            has_required_heading(self.visible(text), "## At A Glance"))

    def test_heading_after_html_comment_still_counts(self):
        text = "<!-- TODO: write this -->\n## At A Glance\nBody.\n"
        self.assertTrue(
            has_required_heading(self.visible(text), "## At A Glance"))

    def test_unterminated_html_comment_hides_rest(self):
        text = "<!--\n## At A Glance\n"
        self.assertFalse(
            has_required_heading(self.visible(text), "## At A Glance"))


if __name__ == "__main__":
    unittest.main()
