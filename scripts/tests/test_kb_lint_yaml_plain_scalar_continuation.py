#!/usr/bin/env python3
"""Field-shaped continuations of plain YAML scalars are linted.

A line indented past a plain scalar's key folds into that scalar, so
``title: Foo`` followed by ``  bar: baz`` is invalid YAML ("mapping
values are not allowed here"), not a nested field. The lint treated
the continuation as a nested field with a clean value and passed it.
Sibling keys at the key's own indent -- including one aligned under a
sequence item's first key -- and genuine folded continuations, flow
collections, and block scalars must keep passing.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class PlainScalarContinuationTests(unittest.TestCase):
    def test_field_shaped_continuations_flagged(self):
        found = errors([
            "title: Foo",
            "  bar: baz",
            "outer:",
            "  title: Foo",
            "    bar: baz",
            "items:",
            "  - name: Foo",
            "     bar: baz",
            "note: Foo",
            "",
            "  bar:",
            "anchored: &a Foo",
            "  bar:\tbaz",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            ["2", "5", "8", "11", "13"])

    def test_valid_continuations_and_siblings_pass(self):
        self.assertEqual(errors([
            "title: Foo",
            "  bar baz",
            "  # note: not a field",
            "next: plain",
            "outer:",
            "  title: Foo",
            "  note: Bar",
            "items:",
            "  - name: Foo",
            "    affiliation: Lab",
            "  - name: Bar",
            "url: see",
            "  http://example.com:8080/x",
            "time: at",
            "  12:30 sharp",
        ]), [])

    def test_mapping_properties_do_not_start_a_plain_scalar(self):
        self.assertEqual(errors([
            "base: &defaults",
            "  title: Name",
            "other: !!map",
            "  key: Value",
            'quoted: &a "name: description"',
            "flow: &record {name: Value}",
        ]), [])

    def test_flow_and_block_values_do_not_fold_as_plain(self):
        self.assertEqual(errors([
            "tags: [a,",
            "  b: c]",
            "notes: |",
            "  nested: text: literal",
            "title: Foo",
            "  bar: baz",
        ]), [
            "Unquoted YAML scalar with ': ' or trailing ':' "
            "in paper.md:6"
        ])


if __name__ == "__main__":
    unittest.main()
