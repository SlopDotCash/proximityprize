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

    def test_block_content_skipped_by_plain_scalar_lint(self):
        lines = ["notes: |", "  nested: text: literal", "title: plain: invalid"]
        errors = lint.lint_plain_yaml_scalars(lint.REPO_ROOT / "paper.md", lines)
        self.assertEqual(len(errors), 1)
        self.assertIn("paper.md:3", errors[0])

    def test_indentation_chomping_and_unicode(self):
        fields = lint.parse_metadata_fields([
            "notes: |2+", "  🌳 # text", "", "bibkey: |-2", "  Smith2020",
        ])
        self.assertEqual(fields["notes"], "🌳 # text\n\n")
        self.assertEqual(fields["bibkey"], "Smith2020")

    def test_folded_indented_code_keeps_line_breaks(self):
        fields = lint.parse_metadata_fields([
            "notes: >-", "  start", "    code", "  end", "", "  next", "  line",
        ])
        self.assertEqual(fields["notes"], "start\n  code\nend\nnext line")

    def test_plain_and_quoted_unchanged(self):
        fields = lint.parse_frontmatter(
            '---\nbibkey: Smith2020\ntitle: "A | B"\n---\n')
        self.assertEqual(fields["bibkey"], "Smith2020")
        self.assertEqual(fields["title"], "A | B")


if __name__ == "__main__":
    unittest.main()
