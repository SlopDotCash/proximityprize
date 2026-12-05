"""Tests for knowledge-base paper scaffolding paths."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldPathsTests(unittest.TestCase):
    def test_normal_key_stays_inside_kb_tree(self):
        paper, metadata = scaffold_paper.scaffold_paths("Smith2024-foo.bar:baz_qux")
        self.assertEqual(paper.parent, scaffold_paper.PAPERS_DIR)
        self.assertEqual(metadata.parent.parent, scaffold_paper.SOURCES_DIR)

    def test_traversal_and_absolute_keys_are_rejected(self):
        for key in ("..", "../evil", "../../evil", "/tmp/evil", "a/b", "a\\b", "", "a b"):
            with self.subTest(key=key):
                with self.assertRaises(ValueError):
                    scaffold_paper.scaffold_paths(key)


if __name__ == "__main__":
    unittest.main()
