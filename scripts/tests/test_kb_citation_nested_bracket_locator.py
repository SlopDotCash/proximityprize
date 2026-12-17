"""A bracketed locator must not hide the citation key before it.

``extract_bracket_keys`` matched only bracket-free spans, so in
``[BCIKS20, Theorem [5]]`` it saw the inner ``[5]`` alone and dropped
BCIKS20 from the citation map. Every balanced group, outermost
included, is a citation group; an unbalanced ``[`` still yields no
group, so it cannot swallow a later citation.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
from extract_lean_citations import extract_bracket_keys  # noqa: E402

KEYS = {"BCIKS20", "AGL24", "BDG24"}


class NestedBracketLocatorTests(unittest.TestCase):
    def assert_keys(self, text, expected):
        self.assertEqual(extract_bracket_keys(text, KEYS), expected)

    def test_bracketed_locator_after_comma(self):
        self.assert_keys("[BCIKS20, Theorem [5]]", {"BCIKS20"})

    def test_bracketed_locator_after_key(self):
        self.assert_keys("[BCIKS20 [Claim 5.4]]", {"BCIKS20"})

    def test_multi_key_list_with_bracketed_locator(self):
        self.assert_keys(
            "[BCIKS20, Theorem [5], AGL24]", {"BCIKS20", "AGL24"})

    def test_inner_key_still_counted(self):
        self.assert_keys("see [[BCIKS20]] for details.", {"BCIKS20"})
        self.assert_keys("[see [BCIKS20]]", {"BCIKS20"})

    def test_unbalanced_bracket_does_not_swallow_later_citation(self):
        self.assert_keys("on [0, n) and [BCIKS20] later.", {"BCIKS20"})

    def test_stray_close_bracket_is_ignored(self):
        self.assert_keys("] [BCIKS20]", {"BCIKS20"})

    def test_deeply_nested_leaf_key_still_counted(self):
        self.assert_keys("[[[[[[[[[[BCIKS20]]]]]]]]]]", {"BCIKS20"})

    def test_code_brackets_still_ignored(self):
        self.assert_keys("variable [Group G] [DecidableEq α]", set())


if __name__ == "__main__":
    unittest.main()
