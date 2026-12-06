"""Tests for knowledge-base paper scaffolding path safety."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldPaperPathTests(unittest.TestCase):
    def test_normal_key_stays_under_papers_and_sources(self):
        paper, metadata = scaffold_paper.scaffold_paths("ABF26")
        self.assertEqual(paper.name, "ABF26.md")
        self.assertEqual(metadata.parent.name, "ABF26")

    def test_traversal_and_control_keys_are_rejected(self):
        for key in ("../../evil", "/tmp/evil", "..", ".", "a/b", r"a\b", "a\nb", ""):
            with self.subTest(key=key):
                with self.assertRaises(ValueError):
                    scaffold_paper.scaffold_paths(key)


if __name__ == "__main__":
    unittest.main()
