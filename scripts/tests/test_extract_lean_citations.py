"""Tests for Lean citation extraction (locator and multi-key forms)."""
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


if __name__ == "__main__":
    unittest.main()
