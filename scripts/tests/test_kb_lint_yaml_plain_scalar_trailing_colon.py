#!/usr/bin/env python3
"""Plain YAML scalars ending in ':' (or containing ':\\t') are linted.

`lint_plain_yaml_scalars` only looked for ': ' inside a plain value, so
`title: Foo:` and `title: Foo:\\tBar` passed even though YAML rejects
both with the same "mapping values are not allowed here" error. A colon
glued to the next word (`Foo:Bar`), a URL, and a time stay valid.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class PlainScalarTrailingColonTests(unittest.TestCase):
    def test_trailing_colon_and_colon_tab_flagged(self):
        found = errors([
            "title: Foo:",
            "subtitle: Foo:   ",
            "note: Foo: # trailing comment",
            "tabbed: Foo:\tBar",
            "outer:",
            "  title: Foo:",
            "authors:",
            "  - name: Foo:",
            "  - name: Foo:\tBar",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            ["1", "2", "3", "4", "6", "8", "9"],
        )

    def test_valid_plain_scalars_pass(self):
        self.assertEqual(errors([
            "title: Foo:Bar",
            "url: https://example.com/path",
            "time: 12:30",
            "quoted: 'Foo:'",
            'double: "Foo:\tBar"',
            "commented: Foo # note: bar",
            "flow: [\"a:\", \"b:\\tc\"]",
            "notes: |",
            "  literal: Foo:",
            "after: plain",
        ]), [])


if __name__ == "__main__":
    unittest.main()
