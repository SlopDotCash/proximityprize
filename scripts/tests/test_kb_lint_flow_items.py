"""Check each YAML collection independently, including wrapped items."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


def errors(text):
    return lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", text.splitlines())


class FlowItems(unittest.TestCase):
    def test_later_quoted_values_are_scanned_independently(self):
        for source in (
            "tags: ['a]b', \"c # d\"]",
            "tags: [a, 'b]c']",
            "tags: [a,\n  'b]c',\n  d]",
            'flow: {"title":"Foo ]", "more":"#"}',
            "tags: [a, &b 'a } b', It's]",
            "list:\n  - &record {name: 'a } b'}",
            "flow: {title: Foo, # note: comment\n  other: 'Foo: Bar'}",
        ):
            with self.subTest(source=source):
                self.assertEqual(errors(source), [])

    def test_quoted_hash_does_not_hide_following_field(self):
        found = errors('tags: [a, "c # d"]\ntitle: Foo: Bar')
        self.assertEqual(found, ["Unquoted YAML scalar with ': ' or trailing ':' in paper.md:2"])

    def test_second_mapping_colon_is_checked_on_every_line(self):
        for source in (
            "flow: {title: Foo,\n  other: Foo: Bar}",
            "flow: {title: Foo\n  continued: Bar}",
            "flow: {title: 'Foo # Bar', other: Foo: Bar}",
        ):
            with self.subTest(source=source):
                found = errors(source)
                self.assertEqual(len(found), 1)
                self.assertIn("Unquoted YAML scalar", found[0])

    def test_anchored_sequence_item_is_checked(self):
        self.assertEqual(errors("list:\n  - &record {name: Value]"),
                         ["Malformed YAML flow collection in paper.md:2"])
