#!/usr/bin/env python3
"""Scaffolded canonical_url must survive YAML round-trip like title/year."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint
import scaffold_paper


class ScaffoldCanonicalUrlTests(unittest.TestCase):
    def test_url_with_comment_and_colon_round_trips(self):
        for url in (
            "https://example.org/paper #fragment",
            "https://example.org/paper: notes",
        ):
            with self.subTest(url=url):
                entry = {"title": "T", "year": "2024", "url": url}
                paper = scaffold_paper.build_paper_template("K", entry)
                fields = lint.parse_frontmatter(paper)
                self.assertEqual(fields["canonical_url"], url)
                metadata = scaffold_paper.build_metadata_template("K", entry)
                meta_fields = lint.parse_metadata_fields(metadata.splitlines())
                self.assertEqual(meta_fields["canonical_url"], url)
                errors = lint.lint_plain_yaml_scalars(
                    scaffold_paper.PAPERS_DIR / "K.md", paper.splitlines()[:10]
                )
                self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
