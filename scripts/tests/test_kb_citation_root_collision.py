"""Distinct Lean roots claiming one relative path must not merge silently.

Overlapping roots reaching the *same* file are deduplicated, but two
different files under different roots can share a relative path
(``a/ArkLib/Foo.lean`` vs ``b/ArkLib/Foo.lean``). The payload keyed by
relative path overwrote the first file's citations while the key map
still counted both edges against the one path.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations


class CitationRootCollisionTests(unittest.TestCase):
    def make_root(self, base, key):
        root = Path(base) / "ArkLib"
        root.mkdir(parents=True)
        (root / "Foo.lean").write_text(f"/-- [{key}] -/\ndef x := 1\n",
                                       encoding="utf-8")
        return root

    def test_same_relative_path_from_distinct_roots_is_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root_a = self.make_root(Path(tmp) / "a", "K1")
            root_b = self.make_root(Path(tmp) / "b", "K2")
            with self.assertRaisesRegex(ValueError, "same citation path"):
                extract_lean_citations.extract_citations(
                    [root_a, root_b], ["K1", "K2"])

    def test_overlapping_roots_same_file_still_deduplicated(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self.make_root(Path(tmp) / "a", "K1")
            payload = extract_lean_citations.extract_citations(
                [root, root], ["K1"])
            self.assertEqual(payload["counts"]["files_with_citations"], 1)
            self.assertEqual(payload["counts"]["total_citation_edges"], 1)


if __name__ == "__main__":
    unittest.main()
