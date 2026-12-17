"""A multi-line quoted frontmatter scalar must not end the block early.

A YAML double- or single-quoted scalar may span lines, and a ``---``
line inside it is scalar content, not the closing delimiter. The
line-based parser closed the frontmatter at that inner ``---``, so
every field after the scalar (``bibkey`` included) read as missing,
the continuation line was parsed as a field of its own, and the
plain-scalar lint flagged the continuation as an unquoted scalar.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class MultilineQuotedFrontmatterTests(unittest.TestCase):
    def test_delimiter_inside_double_quoted_scalar(self):
        fields = lint.parse_frontmatter(
            "---\n"
            'title: "line one\n'
            "---\n"
            'line two"\n'
            "bibkey: K\n"
            "---\n"
            "body\n"
        )
        self.assertEqual(fields["bibkey"], "K")
        self.assertEqual(fields["title"], "line one --- line two")

    def test_single_quoted_scalar_continuation_is_not_a_field(self):
        fields = lint.parse_frontmatter(
            "---\n"
            "title: 'line one\n"
            "continued: not a field'\n"
            "bibkey: K\n"
            "---\n"
        )
        self.assertEqual(fields["bibkey"], "K")
        self.assertNotIn("continued", fields)
        self.assertEqual(fields["title"], "line one continued: not a field")

    def test_escaped_newline_and_blank_line_folding(self):
        fields = lint.parse_frontmatter(
            '---\ntitle: "con\\\n  tinued"\nsummary: \'first\n\n  second\'\n---\n'
        )
        self.assertEqual(fields["title"], "continued")
        self.assertEqual(fields["summary"], "first\nsecond")

    def test_plain_scalar_lint_skips_quoted_continuation(self):
        path = lint.REPO_ROOT / "docs" / "kb" / "papers" / "K.md"
        lines = [
            'title: "line one',
            'continued: a: b"',
            "bibkey: K",
        ]
        self.assertEqual(lint.lint_plain_yaml_scalars(path, lines), [])

    def test_unterminated_quote_still_has_no_frontmatter(self):
        self.assertEqual(
            lint.parse_frontmatter('---\ntitle: "open\nbibkey: K\n---\n'),
            {},
        )


if __name__ == "__main__":
    unittest.main()
