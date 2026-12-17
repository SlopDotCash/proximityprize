"""Tests for braces inside BibTeX directive (@string/@comment) bodies."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


def load(bib):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "refs.bib"
        path.write_text(bib, encoding="utf-8")
        return common.load_bib_entries(path)


class BibDirectiveBracesTests(unittest.TestCase):
    def test_string_macro_with_escaped_open_brace(self):
        entries = load(
            r"@string{foo = {a \{ b}}" + "\n"
            r"@article{k, title={T}, journal = foo}" + "\n"
        )
        self.assertEqual([entry.key for entry in entries], ["k"])
        self.assertEqual(entries[0].fields["journal"], r"a \{ b")

    def test_string_macro_with_close_brace_inside_quotes(self):
        entries = load(
            '@string{foo = "a}b"}\n'
            "@article{k, title={T}, journal = foo}\n"
        )
        self.assertEqual([entry.key for entry in entries], ["k"])
        self.assertEqual(entries[0].fields["journal"], "a}b")

    def test_parenthesized_string_with_escaped_open_brace(self):
        entries = load(
            r"@string(foo = {a \{ b})" + "\n"
            r"@article{k, title={T}, journal = foo}" + "\n"
        )
        self.assertEqual(entries[0].fields["journal"], r"a \{ b")

    def test_comment_with_escaped_brace_does_not_swallow_entry(self):
        entries = load(
            r"@comment{see \{ the notes}" + "\n"
            "@article{k, title={T}}\n"
        )
        self.assertEqual([entry.key for entry in entries], ["k"])


if __name__ == "__main__":
    unittest.main()
