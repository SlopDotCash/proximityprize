#!/usr/bin/env python3
"""Tab separation in frontmatter/metadata YAML is linted.

YAML also forbids tabs as separation whitespace, not only indentation:
``title:\tFoo``, ``- \tx``, a tab inside a plain scalar, between flow
items, or trailing a value are all scanner errors ("found character
'\\t' that cannot start any token"). ``lint_plain_yaml_scalars`` only
flagged a tab in leading whitespace, so every spelling below linted
clean. A tab inside a quoted scalar or after a comment marker is
scalar/comment text and stays valid.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class TabSeparationTests(unittest.TestCase):
    def test_tab_separation_flagged(self):
        cases = [
            ["title:\tFoo"],
            ["- \tx"],
            ["-\tx"],
            ["title: Foo\t"],
            ["title: Foo\tBar"],
            ["title: don't\tstop"],
            ["tags: [a,\tb]"],
            ["tags: [\ta]"],
            ["meta: {a:\t1}"],
            ["- title:\tFoo"],
            ["?\tkey: value"],
            ["title: &anchor\tFoo"],
            ["title: Foo\t# note"],
            ['"title"\t: Foo'],
        ]
        for lines in cases:
            with self.subTest(lines=lines):
                self.assertEqual(
                    errors(lines), ["Tab character in YAML in paper.md:1"])

    def test_tab_in_quotes_and_comments_not_flagged(self):
        cases = [
            ['title: "Foo\tBar"'],
            ["title: 'Foo\tBar'"],
            ['"a\tb": value'],
            ['tags: ["a\tb", c]'],
            ["title: Foo # note\twith tab"],
            ["# note\twith tab", "title: Foo"],
            ['tags: ["a', '\tb"]'],
            ["notes: |", "  text\twith tab"],
        ]
        for lines in cases:
            with self.subTest(lines=lines):
                self.assertEqual(errors(lines), [])


if __name__ == "__main__":
    unittest.main()
