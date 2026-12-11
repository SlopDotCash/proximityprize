"""An empty bibliography must yield an empty citation map, not a crash.

With no known BibTeX keys the citation pattern used to compile to ``\\[()\\]``,
which matches the empty list literal ``[]`` that appears throughout Lean
sources; the empty capture then raised ``KeyError: ''`` when the scan tried
to record it as a cited key.
"""

from pathlib import Path
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB))
import extract_lean_citations  # noqa: E402


class ExtractLeanCitationsTest(unittest.TestCase):
    def _scan(self, source: str, keys: list[str]) -> dict[str, object]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            (root / "Foo.lean").write_text(source, encoding="utf-8")
            return extract_lean_citations.extract_citations(root, keys)

    def test_empty_key_set_ignores_empty_list_literals(self) -> None:
        payload = self._scan("def xs : List Nat := []\n", [])
        self.assertEqual(
            payload["counts"],
            {"files_with_citations": 0, "keys_cited": 0, "total_citation_edges": 0},
        )
        self.assertEqual(payload["files"], {})
        self.assertEqual(payload["keys"], {})

    def test_known_key_is_still_extracted(self) -> None:
        payload = self._scan("/-- See [Smith2020]. -/\ndef xs : List Nat := []\n", ["Smith2020"])
        self.assertEqual(payload["files"], {"ArkLib/Foo.lean": ["Smith2020"]})
        self.assertEqual(payload["keys"], {"Smith2020": ["ArkLib/Foo.lean"]})


if __name__ == "__main__":
    unittest.main()
