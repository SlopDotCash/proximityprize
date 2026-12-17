#!/usr/bin/env python3
"""Indented code right after a heading is still a code block.

without_fenced_blocks only recognised an indented code block after
a blank line. Indented code cannot interrupt a paragraph, but it
can follow a heading (or thematic break / fence) with no blank
line between, so a `<!--` documented there opened an HTML comment
and swallowed every required heading after it.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def has(text):
    return lint.has_required_heading(
        lint.without_fenced_blocks(text), "## At A Glance")


class IndentedCodeAfterHeadingTests(unittest.TestCase):
    def test_after_heading(self):
        self.assertTrue(has("## Intro\n    <!-- example\n\n## At A Glance\n"))

    def test_after_thematic_break(self):
        self.assertTrue(has("Intro.\n\n---\n    <!-- example\n\n## At A Glance\n"))

    def test_paragraph_continuation_still_a_comment(self):
        self.assertFalse(has("Intro\n    <!-- hidden\n\n## At A Glance\n"))


if __name__ == "__main__":
    unittest.main()
