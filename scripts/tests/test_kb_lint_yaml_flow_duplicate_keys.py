#!/usr/bin/env python3
"""Duplicate keys in YAML flow mappings are linted.

Block frontmatter already reports a repeated key (``parse_frontmatter``),
but the flow scanner tracked only delimiters, commas, and mapping
colons, so ``outer: {a: 1, a: 2}`` passed and a YAML reader would
silently keep only the second value. Quoted/plain spellings of one
key, explicit-key and anchor prefixes, nested mappings, value-less
keys, and a repeat on a later line are all the same duplicate, while
nested mappings, one-pair mappings in a sequence, collection keys,
and case-distinct keys stay valid.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class FlowDuplicateKeyTests(unittest.TestCase):
    def test_duplicate_flow_keys_flagged(self):
        found = errors([
            "outer: {a: 1, a: 2}",
            'outer: {"a": 1, a: 2}',
            "outer: {'a': 1, \"a\": 2}",
            "outer: {? a: 1, &x a: 2}",
            "outer: {a: {b: 1, b: 2}}",
            "outer: {a, a}",
            'outer: {"a b": 1, a b: 2}',
            "outer: {a: 1,",
            "  a: 2}",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            ["1", "2", "3", "4", "5", "6", "7", "9"],
        )
        self.assertTrue(
            all(e.startswith("Duplicate YAML flow mapping key") for e in found)
        )

    def test_distinct_flow_keys_pass(self):
        self.assertEqual(errors([
            "outer: {a: 1, b: 2}",
            "outer: {a: {a: 1}, b: [{a: 2}, {a: 3}]}",
            "outer: [a: 1, a: 2]",
            "outer: {[a]: 1, [b]: 2}",
            "outer: {a: 1, A: 2}",
            "outer: {It's: 1, Its: 2}",
            "outer: {a: \"a\", b: 'b'}",
            "outer: {a: [1, 2], b: {c: 3}}",
        ]), [])

    def test_flow_keys_use_the_same_escapes_as_frontmatter(self):
        for mapping in [
            r'{"\u0061": 1, a: 2}',
            r'{"\x61": 1, a: 2}',
            r'{"\U00000061": 1, a: 2}',
            """{"it's": 1, 'it''s': 2}""",
        ]:
            with self.subTest(mapping=mapping):
                self.assertIn("Duplicate YAML flow mapping key", str(errors(["outer: " + mapping])))

    def test_significant_space_and_literal_escape_are_distinct(self):
        self.assertEqual(errors([
            "outer: {a  b: 1, a b: 2}",
            r'outer: {"\n": 1, n: 2}',
            r'outer: {"\u0061": 1, u0061: 2}',
        ]), [])

    def test_explicit_multiline_quoted_key(self):
        for lines in [
            ['outer: {? "a', '  b": 1, "a b": 2}'],
            ['outer: {? "a\\', '  b": 1, ab: 2}'],
        ]:
            with self.subTest(lines=lines):
                self.assertIn("Duplicate YAML flow mapping key", str(errors(lines)))


if __name__ == "__main__":
    unittest.main()
