"""Tests for Lean citation extraction with an empty bibliography."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations


class ExtractCitationsEmptyKeysTests(unittest.TestCase):
    def test_empty_key_set_matches_nothing(self):
        self.assertIsNone(extract_lean_citations.build_pattern([]).search("[]"))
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
