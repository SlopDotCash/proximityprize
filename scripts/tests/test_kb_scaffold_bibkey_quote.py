#!/usr/bin/env python3
"""Scaffolded bibkey must survive YAML round-trip like title/year.

``_SAFE_KEY`` allows a trailing colon and number/bool/null-shaped
keys, but the templates wrote the key as a plain scalar: ``bibkey: a:``
is invalid YAML (and lint_plain_yaml_scalars rejects the scaffolded
page), while ``bibkey: 2024`` / ``bibkey: true`` read back as an int /
bool instead of the key string.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint
import scaffold_paper


class ScaffoldBibkeyQuoteTests(unittest.TestCase):
    def test_yaml_shaped_keys_round_trip(self):
        entry = {"title": "T", "year": "2024"}
        for key in ("a:", "2024", "true", "null", "NS24"):
            with self.subTest(key=key):
                paper = scaffold_paper.build_paper_template(key, entry)
                self.assertIn(f'bibkey: "{key}"', paper.splitlines())
                self.assertEqual(lint.parse_frontmatter(paper)["bibkey"], key)
                self.assertEqual(
                    lint.lint_plain_yaml_scalars(
                        scaffold_paper.PAPERS_DIR / f"{key}.md",
                        paper.splitlines()[:10],
                    ),
                    [],
                )
                metadata = scaffold_paper.build_metadata_template(key, entry)
                self.assertEqual(
                    lint.parse_metadata_fields(metadata.splitlines())["bibkey"],
                    key,
                )
                self.assertEqual(
                    lint.lint_plain_yaml_scalars(
                        scaffold_paper.SOURCES_DIR / key / "metadata.yml",
                        metadata.splitlines(),
                    ),
                    [],
                )


if __name__ == "__main__":
    unittest.main()
