"""Overlapping Lean roots must not double-count citation edges."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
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


if __name__ == "__main__":
    unittest.main()
