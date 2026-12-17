#!/usr/bin/env python3
"""Missing commas and empty entries in YAML flow collections are linted.

The flow scanner checked bracket balance and mapping colons, but not
the commas between items, so two items written back to back
(``tags: [{a: 1} {b: 2}]``, ``tags: ["a" "b"]``), a plain scalar
running into a collection (``tags: [a [b]]``), and empty entries
(``tags: [a,, b]``) all passed even though YAML rejects each.
Trailing commas, empty values, quoted keys, anchors, and a comma on
the line after a comment stay valid.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class FlowCommaTests(unittest.TestCase):
    def test_missing_commas_and_empty_entries_flagged(self):
        found = errors([
            "tags: [{a: 1} {b: 2}]",
            "tags: [[1] [2]]",
            'tags: ["a" "b"]',
            "tags: [{a: 1} b]",
            "tags: [a [b]]",
            "tags: [a,, b]",
            "tags: [, a]",
            "outer: {a: 1,,}",
            "tags: [[a]",
            "  b]",
            'outer: {a: "b" c}',
            "tags: [& [1]]",
            "tags: [!<x [1]]",
            "tags: [& {a: 1}]",
            'tags: [& "a"]',
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            ["1", "2", "3", "4", "5", "6", "7", "8", "10", "11", "12", "13", "14", "15"],
        )
        self.assertTrue(
            all(e.startswith("Malformed YAML flow collection") for e in found)
        )

    def test_malformed_properties_before_quoted_values(self):
        for prefix in ("&", "!<broken", "!!", "!named!"):
            with self.subTest(prefix=prefix):
                found = errors([f'tags: [{prefix} "a"]'])
                self.assertEqual(found, ["Malformed YAML flow collection in paper.md:1"])

    def test_valid_flow_collections_pass(self):
        self.assertEqual(errors([
            "tags: [a,]",
            "outer: {a: 1,}",
            "outer: {a:, b: 2}",
            "tags: []",
            "outer: {}",
            "tags: [[a], {b: c}]",
            'outer: {"a":1}',
            "outer: {'a' : 1}",
            'tags: ["a": 1, "b": 2]',
            "tags: [&x [1], *x]",
            "tags: [! [1]]",
            "tags: [!<x> [1]]",
            "tags: [!foo [1]]",
            'tags: [&x "a", !foo "b"]',
            "outer: {a: &v [1], b: *v}",
            "tags: [a b, c]",
            "tags: [It's, fine]",
            "tags: [[a] # note",
            "  , b]",
            "tags: [[a]",
            "  , b]",
            "outer: {a: [1], b: {c: 2}}",
            "tags: ['a]b', \"c # d\"]",
            "list:",
            "  - {a: b}",
            "  - c",
        ]), [])


if __name__ == "__main__":
    unittest.main()
