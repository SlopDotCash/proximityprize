#!/usr/bin/env python3
"""A heading inside an HTML block is not a rendered heading.

without_fenced_blocks strips fenced code and HTML comments, but a
required heading quoted inside a raw HTML block (`<div> ... </div>`
or `<pre> ... </pre>`) still satisfied the required-heading check
even though CommonMark renders that block as raw HTML, not a
section heading. Markdown after the block (past a blank line, as
GitHub renders inside <details>) must still count.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

HEADING = "## At A Glance"


def has(text):
    return lint.has_required_heading(lint.without_fenced_blocks(text), HEADING)


class HtmlBlockHeadingTests(unittest.TestCase):
    def test_heading_inside_div_block_does_not_count(self):
        self.assertFalse(has("<div>\n## At A Glance\n</div>\n"))

    def test_heading_inside_pre_block_does_not_count(self):
        self.assertFalse(has("<pre>\n\n## At A Glance\n\n</pre>\n"))

    def test_lookalike_closing_tag_keeps_pre_block_open(self):
        self.assertFalse(has("<pre>\n</prefix>\n## At A Glance\n</pre>\n"))

    def test_heading_after_html_block_still_counts(self):
        self.assertTrue(has("<div>\nquoted\n</div>\n\n## At A Glance\n"))
        self.assertTrue(has("<details>\n\n## At A Glance\n\n</details>\n"))

    def test_plain_heading_unchanged(self):
        self.assertTrue(has("intro\n\n## At A Glance\n\ntext\n"))


if __name__ == "__main__":
    unittest.main()
