"""Tests for Lean citation extraction: overlapping roots and an empty bibliography."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations
from extract_lean_citations import extract_citations


class ExtractCitationsRoots(unittest.TestCase):
    def test_overlapping_roots_count_each_file_once(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder) / "ArkLib"
            nested = root / "Research"
            nested.mkdir(parents=True)
            (nested / "A.lean").write_text("-- [Key2020]\n", encoding="utf-8")
            payload = extract_citations([root, nested], ["Key2020"])
            self.assertEqual(payload["counts"]["files_with_citations"], 1)
            self.assertEqual(payload["counts"]["total_citation_edges"], 1)
            self.assertEqual(len(payload["keys"]["Key2020"]), 1)


class ExtractCitationsEmptyKeysTests(unittest.TestCase):
    def test_empty_key_set_matches_nothing(self):
        # The bracket-group extractor replaced the old regex alternation; an
        # empty key set must still not invent an empty citation key from "[]".
        self.assertEqual(extract_lean_citations.extract_bracket_keys("[]", set()), set())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            (root / "Foo.lean").write_text(
                "def x := []\n-- [Smith2024]\n", encoding="utf-8"
            )
            payload = extract_lean_citations.extract_citations([root], [])
            self.assertEqual(payload["counts"]["files_with_citations"], 0)
            self.assertEqual(payload["counts"]["keys_cited"], 0)
            self.assertEqual(payload["files"], {})
            self.assertEqual(payload["keys"], {})

    def test_known_key_still_matches(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            (root / "Foo.lean").write_text(
                "def x := []\n-- [Smith2024]\n", encoding="utf-8"
            )
            payload = extract_lean_citations.extract_citations([root], ["Smith2024"])
            self.assertEqual(payload["files"], {"ArkLib/Foo.lean": ["Smith2024"]})


if __name__ == "__main__":
    unittest.main()
