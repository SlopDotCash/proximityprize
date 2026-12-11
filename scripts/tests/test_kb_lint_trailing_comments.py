"""Trailing YAML comments in KB frontmatter are not part of the value."""

import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint  # noqa: E402


class FrontmatterTrailingCommentTests(unittest.TestCase):
    def test_plain_and_quoted_values_drop_trailing_comments(self):
        fields = lint.parse_frontmatter(
            "---\n"
            "bibkey: ABF26 # the key\n"
            "canonical_url: https://example.org/paper#frag # mirror\n"
            'title: "A: B" # note\n'
            "source_metadata: ../sources/ABF26/metadata.yml # local\n"
            "---\n"
            "body\n"
        )
        self.assertEqual(fields["bibkey"], "ABF26")
        self.assertEqual(
            fields["canonical_url"], "https://example.org/paper#frag"
        )
        # parse_frontmatter also unquotes scalars, so the quoted title keeps
        # its inner ': ' and loses only the trailing comment and the quotes.
        self.assertEqual(fields["title"], "A: B")
        self.assertEqual(
            fields["source_metadata"], "../sources/ABF26/metadata.yml"
        )

    def test_hash_without_preceding_space_stays_in_plain_value(self):
        fields = lint.parse_frontmatter(
            "---\ncanonical_url: https://example.org/paper#frag\n---\nbody\n"
        )
        self.assertEqual(
            fields["canonical_url"], "https://example.org/paper#frag"
        )

    def test_comment_colon_is_not_an_unquoted_scalar_error(self):
        path = lint.REPO_ROOT / "docs" / "kb" / "papers" / "ABF26.md"
        errors = lint.lint_plain_yaml_scalars(
            path,
            [
                'title: "A: B" # note',
                "bibkey: ABF26 # note: not a mapping",
                "canonical_url: https://example.org/paper#frag",
            ],
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
