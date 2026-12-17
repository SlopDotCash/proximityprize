#!/usr/bin/env python3
"""Plain YAML scalars starting with a reserved indicator are linted.

``@`` and backtick are reserved indicators in YAML: a plain scalar may
not start with either, so ``title: @foo`` is a scanner error rather
than the string "@foo". The colon check in ``lint_plain_yaml_scalars``
let every spelling through -- field value, plain key, sequence item,
and anchored/tagged scalar alike. Both characters stay ordinary text
later in a scalar, inside quotes, in block-scalar content, in comments,
and at the start of a folded continuation line.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(lines):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)


class ReservedIndicatorTests(unittest.TestCase):
    def test_reserved_starts_flagged(self):
        found = errors([
            "title: @foo",
            "title: `foo",
            "@key: value",
            "`key: value",
            "- @foo",
            "- `foo",
            "title: &anchor @foo",
            "title: !tag `foo",
            "- name: @foo",
            "title: @",
        ])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found],
            [str(n) for n in range(1, 11)],
        )
        self.assertTrue(all(
            e.startswith("Unquoted YAML scalar starts with reserved indicator")
            for e in found
        ))

    def test_reserved_key_flagged_with_quoted_or_empty_value(self):
        found = errors(['@key: "value"', "@other:"])
        self.assertEqual(
            [e.rsplit(":", 1)[1] for e in found], ["1", "2"]
        )

    def test_nested_reserved_starts(self):
        for lines in (
            ["outer: [@foo]"],
            ["outer: {a: !tag @bad}"],
            ["outer: {`key: v}"],
            ["outer: [ok,", "  &anchor `foo]"],
            ["outer:", "  ? @key"],
            ["outer:", "  @value"],
        ):
            with self.subTest(lines=lines):
                found = errors(lines)
                self.assertEqual(len(found), 1)
                self.assertIn("reserved indicator", found[0])
                self.assertTrue(found[0].endswith(f":{len(lines)}"))

    def test_flow_text_and_folded_values_pass(self):
        self.assertEqual(errors([
            'outer: {a: &q "@yes", b: [x@y, a`z]}',
            'next: [ordinary @word, !tag "`"]',
            'folded:',
            '  text',
            '  @more',
        ]), [])

    def test_ordinary_uses_pass(self):
        self.assertEqual(errors([
            'title: "@foo"',
            "title: '`foo'",
            '"@key": value',
            "title: a@b",
            "title: a`b",
            "title: mail@example.com",
            "- foo",
            "  @bar",
            "notes: |",
            "  @literal",
            "# @comment: `also fine`",
        ]), [])


if __name__ == "__main__":
    unittest.main()
