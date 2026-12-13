"""Dedup report lines must survive line breaks in names and paths.

A quoted Lean name may contain a newline (``«foo\nbar»`` -- a
quoted component may hold any character but ``»``), and a tracked
path may contain one too. Left literal, the break split the report
heading/bullet across lines (the link destination was already
percent-quoted, but its text was not), so the continuation read as
stray report text.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


def decl(short, name, namespace):
    return {"short_name": short, "name": name, "kind": "def",
            "namespace": namespace, "line": 1, "doc": ""}


class DedupNewlineNameTests(unittest.TestCase):
    def test_newline_name_stays_on_one_report_line(self):
        data = {"files": {
            "a.lean": {"declarations": [
                decl("foo\nbar", "Foo.\u00abfoo\nbar\u00bb", "Foo")]},
            "b.lean": {"declarations": [
                decl("foo\nbar", "Bar.\u00abfoo\nbar\u00bb", "Bar")]},
        }, "stats": {}}
        lines = dedup.render_short_name_report(dedup.collect_groups(data), 2)
        self.assertIn(r"### `foo\nbar` (2 declarations, 2 files)", lines)
        self.assertTrue(
            any(r"`def Foo.«foo\nbar»`" in line for line in lines), lines)
        self.assertFalse(any("\n" in line for line in lines), lines)

    def test_newline_in_path_escapes_link_text(self):
        link = dedup._file_link("ArkLib/Foo\nBar.lean", 3)
        self.assertTrue(link.startswith(r"[ArkLib/Foo\nBar.lean:3]("), link)
        self.assertIn("ArkLib/Foo%0ABar.lean#L3", link)

    def test_plain_name_and_path_unchanged(self):
        self.assertEqual(dedup._code_span("foobar"), "`foobar`")
        self.assertTrue(
            dedup._file_link("ArkLib/Foo.lean", 3).startswith(
                "[ArkLib/Foo.lean:3]("))


if __name__ == "__main__":
    unittest.main()
