#!/usr/bin/env python3
"""Nested/list plain YAML scalars are linted like top-level ones.

`lint_plain_yaml_scalars` skipped every indented or dash-led line, so
`  title: Foo: Bar` under a mapping and `- name: Foo: Bar` in a list
-- the same invalid YAML as the top-level spelling -- passed, while
the indent skip was also the only thing keeping block-scalar content
from being flagged. Block scalars are now tracked explicitly.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class NestedPlainScalarTests(unittest.TestCase):
    def test_nested_and_list_fields_flagged(self):
        found = errors([
            "outer:",
            "  title: Foo: Bar",
            "authors:",
            "  - name: Foo: Bar",
            "    affiliation: Lab: North",
            "- - name: Foo: Bar",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found], ["2", "4", "5", "6"])

    def test_valid_nested_and_list_fields_pass(self):
        self.assertEqual(errors([
            "outer:",
            "  title: plain",
            '  quoted: "Foo: Bar"',
            "authors:",
            "  - name: Smith",
            "  - Foo: Bar",
            "tags: [\"a: b\"]",
        ]), [])

    def test_block_scalar_content_skipped_then_sibling_flagged(self):
        found = errors([
            "notes: |",
            "  nested: text: literal",
            "outer:",
            "  notes: >-",
            "    folded: text: literal",
            "  title: Foo: Bar",
            "items:",
            "  - notes: |",
            "      item: text: literal",
            "    title: Foo: Bar",
            "  - |",
            "    bare: text: literal",
            "  - name: Foo: Bar",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found], ["6", "10", "13"])

    def test_sequence_items_can_be_flows_or_wrapped_strings(self):
        found = errors([
            "items:",
            '  - {name: "Lab: North"}',
            '  - ["Lab: North", "Lab: South"]',
            '  - "quoted',
            '    field: not: a field"',
            '  - field: bad: value',
        ])
        self.assertEqual([e.rsplit(":", 1)[1] for e in found], ["6"])

    def test_multiline_quoted_nested_value_skipped(self):
        self.assertEqual(errors([
            "outer:",
            '  title: "a long',
            '    quoted: text: literal"',
            "  status: stub",
        ]), [])


if __name__ == "__main__":
    unittest.main()
