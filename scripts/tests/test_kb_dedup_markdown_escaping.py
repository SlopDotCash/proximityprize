"""Dedup report markdown must survive backticks/brackets in names.

A quoted Lean name may contain a backtick (``«foo`bar»``), which broke
out of the report's single-backtick code spans, and a file path
containing ``]`` broke the link text of its declaration-site link
(the destination was already URL-quoted).
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


def decl(short, name, namespace):
    return {"short_name": short, "name": name, "kind": "def",
            "namespace": namespace, "line": 1, "doc": ""}


class DedupMarkdownEscapingTests(unittest.TestCase):
    def test_backtick_name_uses_longer_code_fence(self):
        data = {"files": {
            "a.lean": {"declarations": [decl("foo`bar", "Foo.foo`bar", "Foo")]},
            "b.lean": {"declarations": [decl("foo`bar", "Bar.foo`bar", "Bar")]},
        }, "stats": {}}
        lines = dedup.render_short_name_report(dedup.collect_groups(data), 2)
        self.assertIn("### ``foo`bar`` (2 declarations, 2 files)", lines)
        self.assertTrue(any("``def Foo.foo`bar``" in line for line in lines))

    def test_bracket_in_path_escapes_link_text(self):
        link = dedup._file_link("ArkLib/Foo]Bar.lean", 3)
        self.assertTrue(link.startswith(r"[ArkLib/Foo\]Bar.lean:3]("), link)
        self.assertIn("ArkLib/Foo%5DBar.lean#L3", link)

    def test_plain_name_unchanged(self):
        data = {"files": {
            "a.lean": {"declarations": [decl("foobar", "Foo.foobar", "Foo")]},
            "b.lean": {"declarations": [decl("foobar", "Bar.foobar", "Bar")]},
        }, "stats": {}}
        lines = dedup.render_short_name_report(dedup.collect_groups(data), 2)
        self.assertIn("### `foobar` (2 declarations, 2 files)", lines)


if __name__ == "__main__":
    unittest.main()
