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

    def test_relative_and_absolute_links_keep_the_full_path(self):
        paths = ["scripts/probes/a/foo(1).py", "scripts/probes/b/foo(1).py"]
        by_name = {"foo(1).py": paths}
        for text in ("../../a/foo(1).py#L7",
                     "https://example.org/tree/main/scripts/probes/a/foo(1).py?raw=1",
                     "./a/foo%281%29.py:9"):
            with self.subTest(text=text):
                self.assertEqual(apr.reference_targets(text, by_name), {paths[0]})

    def test_matching_a_component_does_not_expose_inner_tokens(self):
        by_name = {"foo.py": ["scripts/probes/foo.py"],
                   "wrap(foo.py)": ["scripts/probes/wrap(foo.py)"]}
        self.assertEqual(apr.reference_targets("wrap(foo.py)", by_name),
                         {"scripts/probes/wrap(foo.py)"})

    def test_longer_filename_is_not_a_mention(self):
        by_name = {"foo(1).py": ["scripts/probes/foo(1).py"]}
        for text in ("see `foo(1).py.bak`", "foo(1).py+extra", "foo(1).py/sub",
                     "other/foo(1).py", "prefix+foo(1).py"):
            with self.subTest(text=text):
                self.assertEqual(apr.reference_targets(text, by_name), set())


if __name__ == "__main__":
    unittest.main()
