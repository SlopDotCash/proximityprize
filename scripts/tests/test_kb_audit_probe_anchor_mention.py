"""An evidence mention carrying a #anchor still references the file.

Query strings and ``#L`` line anchors were already stripped before
lookup, but a Markdown section anchor (``notes.md#section``) was not,
so a link to a section of an evidence file left it reported as
unreferenced.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as apr

BY_NAME = {
    "notes.md": ["docs/research/sources/notes.md"],
    "foo.py": ["scripts/probes/foo.py"],
}


class AnchorMentionTests(unittest.TestCase):
    def test_markdown_anchor_mention_counts(self):
        self.assertEqual(
            apr.reference_targets("see [x](notes.md#section)", BY_NAME),
            {"docs/research/sources/notes.md"})

    def test_path_qualified_anchor_mention_counts(self):
        self.assertEqual(
            apr.reference_targets(
                "see docs/research/sources/notes.md#results", BY_NAME),
            {"docs/research/sources/notes.md"})

    def test_anchor_on_code_file_counts(self):
        self.assertEqual(
            apr.reference_targets("see foo.py#main", BY_NAME),
            {"scripts/probes/foo.py"})

    def test_unrelated_anchor_still_ignored(self):
        self.assertEqual(
            apr.reference_targets("see other.md#section", BY_NAME), set())


if __name__ == "__main__":
    unittest.main()
