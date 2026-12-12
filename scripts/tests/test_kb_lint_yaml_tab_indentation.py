#!/usr/bin/env python3
"""Tab indentation in frontmatter/metadata YAML is linted.

YAML forbids tabs for indentation: a tab in a line's leading whitespace
is a scanner error ("found character '\\t' that cannot start any
token"), whether the line is a field, a nested key, a sequence item, a
comment, or blank. ``lint_plain_yaml_scalars`` stripped leading tabs
like spaces, so every spelling linted clean. A tab past a block
scalar's indent is literal content, and one inside a multi-line
quoted scalar is scalar text; both stay valid.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class TabIndentationTests(unittest.TestCase):
    def test_tab_indented_lines_flagged(self):
        cases = [
            ["\ttitle: Foo"],
            ["outer:", " \tnested: value"],
            ["outer:", "\t- item"],
            ["\t# note", "title: Foo"],
            ["title: Foo", "\t", "author: Bar"],
            ["title: Foo", "\tcontinuation"],
            ["tags: [a,", "\tb]"],
            ["notes: |", "  text", "\ttitle: Foo"],
        ]
        for lines in cases:
            with self.subTest(lines=lines):
                found = errors(lines)
                self.assertEqual(len(found), 1)
                self.assertTrue(found[0].startswith("Tab indentation in YAML"))

    def test_tab_before_the_block_content_column_is_indentation(self):
        cases = [
            ["notes: |", "    first", "  \tsecond"],
            ["notes: >2", " \tfirst"],
            ["outer:", "  notes: |3- # comment", "    \tfirst"],
            ["- notes: |+2", "   \tfirst"],
            ["- - |2", "   \tfirst"],
            ["- >2", " \tfirst"],
        ]
        for lines in cases:
            with self.subTest(lines=lines):
                self.assertEqual(
                    errors(lines), [f"Tab indentation in YAML in paper.md:{len(lines)}"])

    def test_tab_at_the_block_content_column_is_text(self):
        cases = [
            ["notes: |", "    first", "    \tsecond"],
            ["notes: >2", "  \tfirst"],
            ["outer:", "  notes: |3- # comment", "     \tfirst"],
            ["- notes: |+2", "    \tfirst"],
            ["- - |2", "    \tfirst"],
            ["- >2", "  \tfirst"],
            ["notes: !!str |", "  \ttext"],
            ["notes: &description |", "  \ttext"],
            ["- !!str |", "  \ttext"],
        ]
        for lines in cases:
            with self.subTest(lines=lines):
                self.assertEqual(errors(lines), [])

    def test_standalone_header_uses_the_containing_key_or_dash(self):
        for lines in (
            ["notes:", "  |", "  \ttext"],
            ["notes:", "  # comment", "  >2", "  \ttext"],
            ["items:", "  -", "    |2", "    \ttext"],
            ["- notes:", "    |2", "    \ttext"],
        ):
            with self.subTest(lines=lines):
                self.assertEqual(errors(lines), [])
        self.assertEqual(
            errors(["notes:", "  >2", " \ttext"]),
            ["Tab indentation in YAML in paper.md:3"])

    def test_valid_tabs_not_flagged(self):
        cases = [
            ["title: Foo", "author: Bar"],
            ["outer:", "  nested: value"],
            ["notes: |", "  \ttext", "title: Foo"],
            ["outer:", "  notes: |", "   \ttext"],
            ['title: "a', '\tb"', "author: Bar"],
            ['tags: ["a', '\tb"]'],
            ["title: Foo # note\twith tab"],
        ]
        for lines in cases:
            with self.subTest(lines=lines):
                self.assertEqual(errors(lines), [])


if __name__ == "__main__":
    unittest.main()
