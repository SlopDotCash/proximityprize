#!/usr/bin/env python3
"""Plain scalars inside a flow collection are linted too.

`lint_plain_yaml_scalars` exempted every flow value, so
`outer: {title: Foo: Bar}` passed even though YAML rejects the second
mapping colon in a segment, just as it rejects `title: Foo: Bar`.
Quoted items, nested mapping separators, URLs, and times stay valid.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class FlowMappingPlainScalarTests(unittest.TestCase):
    def test_second_mapping_colon_in_flow_flagged(self):
        found = errors([
            "outer: {title: Foo: Bar}",
            "outer: {title: Foo:}",
            "outer: {title: Foo:, note: Bar}",
            "outer: {title: Foo:\tBar}",
            "outer: {a: {title: Foo: Bar}}",
            "outer: {title: Foo, note: Bar: Baz}",
            "authors: [{name: Foo: Bar}]",
            "items: [Foo: Bar: Baz]",
            "list:",
            "  - {title: Foo: Bar}",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            ["1", "2", "3", "4", "5", "6", "7", "8", "10"],
        )

    def test_valid_flow_collections_pass(self):
        self.assertEqual(errors([
            "outer: {title: Foo}",
            "outer: {title: 'Foo: Bar', note: \"x: y\"}",
            "outer: {url: https://example.com/a:b, time: 12:30}",
            "outer: {title: Foo:Bar}",
            "outer: {title:}",
            "outer: {title: &a 'Foo: Bar'}",
            "items: [Foo: Bar, Baz: Qux]",
            'committed_artifacts: ["notes: draft.pdf", "scan.pdf"]',
            "outer: {title: Foo} # note: x: y",
            "list:",
            "  - {title: Foo}",
        ]), [])


if __name__ == "__main__":
    unittest.main()
