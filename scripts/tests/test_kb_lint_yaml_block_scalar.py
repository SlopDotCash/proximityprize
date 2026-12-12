#!/usr/bin/env python3
"""YAML block scalars in frontmatter/metadata read as their content.

A field written as a literal or folded block scalar (`bibkey: |`
with the value indented on the next line, a common YAML spelling
for long titles/notes) read back as the literal string "|" or ">",
so lint reported a bibkey mismatch on a correct page and a
canonical_url block scalar compared as "|" for duplicate checks.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class YamlBlockScalarTests(unittest.TestCase):
    def test_literal_block_scalar_frontmatter(self):
        fields = lint.parse_frontmatter(
            "---\nbibkey: |\n  Smith2020\n"
            "canonical_url: |-\n  https://example.com/paper#frag\n"
            "status: stub\n---\nbody\n")
        self.assertEqual(fields["bibkey"], "Smith2020\n")
        self.assertEqual(
            fields["canonical_url"], "https://example.com/paper#frag")
        self.assertEqual(fields["status"], "stub")

    def test_folded_block_scalar_title(self):
        fields = lint.parse_frontmatter(
            "---\ntitle: >-\n  A long\n  paper title\nbibkey: Smith2020\n---\n")
        self.assertEqual(fields["title"], "A long paper title")
        self.assertEqual(fields["bibkey"], "Smith2020")

    def test_block_scalar_metadata(self):
        fields = lint.parse_metadata_fields(
            ["bibkey: Smith2020", "notes: |", "  first line", "  second line"])
        self.assertEqual(fields["notes"], "first line\nsecond line\n")

    def test_plain_and_quoted_unchanged(self):
        fields = lint.parse_frontmatter(
            '---\nbibkey: Smith2020\ntitle: "A | B"\n---\n')
        self.assertEqual(fields["bibkey"], "Smith2020")
        self.assertEqual(fields["title"], "A | B")


if __name__ == "__main__":
    unittest.main()
