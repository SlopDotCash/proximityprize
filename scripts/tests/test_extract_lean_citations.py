"""Tests for Lean citation extraction (locator and multi-key forms).

An empty bibliography must also yield an empty citation map, not a crash: the
empty list literal ``[]`` that appears throughout Lean sources must never be
recorded as a cited (empty) key.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations


KEYS = {"BCIKS20", "AGL24", "BDG24", "GG25", "Marlin"}


class ExtractBracketKeysTests(unittest.TestCase):
    def assert_keys(self, text: str, expected: set[str]) -> None:
        self.assertEqual(
            extract_lean_citations.extract_bracket_keys(text, KEYS), expected
        )

    def test_bare_key(self):
        self.assert_keys("see [BCIKS20] for the bound.", {"BCIKS20"})

    def test_locator_after_comma(self):
        self.assert_keys("[BCIKS20, Claim 5.4] over `K`.", {"BCIKS20"})

    def test_locator_after_space(self):
        self.assert_keys("ABF26 Theorem 3.10 [AGL24 Thm 1.1].", {"AGL24"})

    def test_locator_section_sign(self):
        self.assert_keys("This is the §3 generalisation of `[BCIKS20 §5]`.", {"BCIKS20"})

    def test_multi_key_list(self):
        self.assert_keys("**ABF26 Theorem 3.10 [BDG24, AGL24].**", {"BDG24", "AGL24"})

    def test_multi_key_semicolon_with_locators(self):
        self.assert_keys(
            "[GG25 Thm 2 / eprint 2025/2110; BCIKS20 Thm 5.1]",
            {"GG25", "BCIKS20"},
        )

    def test_unknown_key_ignored(self):
        self.assert_keys("see [UNKNOWN26] and [BCIKS20].", {"BCIKS20"})

    def test_code_bracket_ignored(self):
        self.assert_keys("variable {G : Type*} [Group G] (p : ℕ)", set())

    def test_unbalanced_bracket_does_not_swallow_later_citation(self):
        self.assert_keys("on [0, n) and [BCIKS20] later.", {"BCIKS20"})

    def test_nested_brackets(self):
        self.assert_keys("see [[BCIKS20]] for details.", {"BCIKS20"})

    def test_unbracketed_prose_mention_not_counted(self):
        # "Marlin" here names the protocol in prose, not a paper citation.
        self.assert_keys("[BCIKS20], used by Aurora, Marlin, and Varuna.", {"BCIKS20"})


class ExtractCitationsTests(unittest.TestCase):
    def test_extract_citations_maps_locator_forms(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            probe = root / "Probe.lean"
            probe.parent.mkdir(parents=True)
            probe.write_text(
                "/-! # Probe\n\nSee [BCIKS20, Claim 5.4] and [BDG24, AGL24].\n-/",
                encoding="utf-8",
            )
            payload = extract_lean_citations.extract_citations(
                [root], sorted(KEYS)
            )
            self.assertEqual(
                payload["files"],
                {"ArkLib/Probe.lean": ["AGL24", "BCIKS20", "BDG24"]},
            )
            self.assertEqual(
                payload["counts"],
                {
                    "files_with_citations": 1,
                    "keys_cited": 3,
                    "total_citation_edges": 3,
                },
            )

    def test_repeated_root_matches_single_root(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "ArkLib"
            root.mkdir()
            (root / "Probe.lean").write_text("/-! See [BCIKS20]. -/", encoding="utf-8")
            keys = sorted(KEYS)
            single = extract_lean_citations.extract_citations([root], keys)
            repeated = extract_lean_citations.extract_citations(
                [root, root / ".." / "ArkLib"], keys
            )
            self.assertEqual(repeated, single)
            self.assertEqual(repeated["lean_roots"], ["ArkLib"])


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

    def test_masked_pass_does_not_depend_on_other_citations(self) -> None:
        # The nested bracket inside the string literal breaks the raw
        # bracket span, so the raw pass sees no citation here. Blanking
        # the literal completes the span; gating the masked pass on raw
        # citations dropped Smith2020 from this file while counting it
        # in the same file with an unrelated [Jones2021] added.
        payload = self._scan(
            'def xs := [Smith2020, "[main]"]\n', ["Smith2020", "Jones2021"]
        )
        self.assertEqual(payload["files"], {"ArkLib/Foo.lean": ["Smith2020"]})
        self.assertEqual(payload["keys"], {"Smith2020": ["ArkLib/Foo.lean"]})

    def test_known_key_is_still_extracted(self) -> None:
        payload = self._scan("/-- See [Smith2020]. -/\ndef xs : List Nat := []\n", ["Smith2020"])
        self.assertEqual(payload["files"], {"ArkLib/Foo.lean": ["Smith2020"]})
        self.assertEqual(payload["keys"], {"Smith2020": ["ArkLib/Foo.lean"]})


if __name__ == "__main__":
    unittest.main()
