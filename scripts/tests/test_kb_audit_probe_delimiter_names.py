"""Evidence filenames containing token delimiters must still be found.

The mention tokenizer splits on ``()[]{}<>'"`|\\``, so a probe named
``foo(1).py`` (the spelling browsers give duplicate downloads) was split
into ``foo`` / ``1`` / ``.py`` and a page mentioning it still reported
the file as unreferenced.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import audit_probe_retention as apr


class DelimiterNameTests(unittest.TestCase):
    def test_bare_and_qualified_paren_mentions_count(self):
        by_name = {"foo(1).py": ["scripts/probes/foo(1).py"]}
        for text in ("see `foo(1).py`", "see scripts/probes/foo(1).py.",
                     "see [probe](scripts/probes/foo(1).py)"):
            with self.subTest(text=text):
                self.assertEqual(
                    apr.reference_targets(text, by_name),
                    {"scripts/probes/foo(1).py"})

    def test_qualified_paren_mention_stays_qualified(self):
        by_name = {"foo(1).py": ["scripts/probes/a/foo(1).py",
                                 "scripts/probes/b/foo(1).py"]}
        self.assertEqual(
            apr.reference_targets("see ../a/foo(1).py:3", by_name),
            {"scripts/probes/a/foo(1).py"})
        # A bare mention stays ambiguous and counts for both.
        self.assertEqual(
            apr.reference_targets("see `foo(1).py`", by_name),
            {"scripts/probes/a/foo(1).py", "scripts/probes/b/foo(1).py"})

    def test_other_delimiters_and_delimiter_directory(self):
        by_name = {
            "foo[1].py": ["scripts/probes/foo[1].py"],
            "bar.py": ["scripts/probes/foo(1)/bar.py"],
        }
        self.assertEqual(
            apr.reference_targets("see `foo[1].py`", by_name),
            {"scripts/probes/foo[1].py"})
        self.assertEqual(
            apr.reference_targets("see scripts/probes/foo(1)/bar.py", by_name),
            {"scripts/probes/foo(1)/bar.py"})

    def test_longer_filename_is_not_a_mention(self):
        by_name = {"foo(1).py": ["scripts/probes/foo(1).py"]}
        self.assertEqual(
            apr.reference_targets("see `foo(1).py.bak`", by_name), set())


if __name__ == "__main__":
    unittest.main()
