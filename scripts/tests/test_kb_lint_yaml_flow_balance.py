#!/usr/bin/env python3
"""Malformed YAML flow collections are linted.

``lint_plain_yaml_scalars`` exempted every flow value from the plain
scalar check, so an unbalanced or mismatched collection
(``tags: [a, b}``), text after it closes (``tags: [a, b] extra``), and
a collection left open at end of frontmatter all passed even though
YAML rejects each.  A collection may still span lines, carry comments,
and hold quoted brackets or ``#`` signs, and brackets inside a plain
scalar or block scalar are not flow at all.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class FlowBalanceTests(unittest.TestCase):
    def test_malformed_flow_collections_flagged(self):
        found = errors([
            "tags: [a, b}",
            "tags: [a, b] extra",
            "outer: {a: [1, 2}",
            "list:",
            "  - [a, b] extra",
            "tags: [a,",
            "  b}",
            "tags: [a,",
            "---",
            "tags: [a, b",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            ["1", "2", "3", "5", "7", "9", "10"],
        )

    def test_valid_flow_collections_pass(self):
        self.assertEqual(errors([
            "tags: [a, b]",
            "tags: [[a], {b: c}]",
            "tags: ['a]b', \"c # d\"]",
            "tags: [It's, fine]",
            "outer: {title: Foo} # note: x",
            "tags: [a]#ok",
            "flow: &record {name: Value}",
            "tags: [a,",
            "  b: c]",
            "tags: [a, # comment",
            "  b]",
            "tags: [a,",
            "  'b]c',",
            "  d]",
            "title: Foo [bar]",
            "notes: |",
            "  [not: flow",
            "next: ok",
            "list:",
            "  - {a: b}",
            "  - c",
        ]), [])


if __name__ == "__main__":
    unittest.main()
