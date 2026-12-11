"""Tests for quoted YAML scalars and duplicate keys in KB paper frontmatter."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class FrontmatterQuotingTests(unittest.TestCase):
    def test_quoted_bibkey_and_url_match_plain_spellings(self):
        fields = lint.parse_frontmatter(
            "---\n"
            'bibkey: "ABF26"\n'
            "canonical_url: 'https://example.org/paper'\n"
            "source_metadata: ../sources/ABF26/metadata.yml\n"
            "---\n"
            "body\n"
        )
        self.assertEqual(fields["bibkey"], "ABF26")
        self.assertEqual(fields["canonical_url"], "https://example.org/paper")
        self.assertEqual(fields["source_metadata"], "../sources/ABF26/metadata.yml")

    def test_single_quote_doubling_and_plain_values(self):
        fields = lint.parse_frontmatter(
            "---\ntitle: 'It''s quoted'\nstatus: seeded\n---\nbody\n"
        )
        self.assertEqual(fields["title"], "It's quoted")
        self.assertEqual(fields["status"], "seeded")


class ParseFrontmatterTest(unittest.TestCase):
    def test_duplicate_key_is_reported(self) -> None:
        errors: list[str] = []
        fields = lint.parse_frontmatter(
            "---\nbibkey: wrong\nbibkey: right\n---\n",
            errors,
            "papers/right.md",
        )
        self.assertEqual(fields["bibkey"], "right")
        self.assertEqual(
            errors, ["Duplicate frontmatter key 'bibkey' in papers/right.md"]
        )

    def test_unique_keys_report_nothing(self) -> None:
        errors: list[str] = []
        fields = lint.parse_frontmatter(
            "---\nbibkey: right\ntitle: Right\n---\n",
            errors,
            "papers/right.md",
        )
        self.assertEqual(fields, {"bibkey": "right", "title": "Right"})
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
