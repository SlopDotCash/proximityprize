"""Regression tests for BibTeX directives in the knowledge-base parser."""
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
from common import load_bib_entries


class BibSpecialEntries(unittest.TestCase):
    def test_string_comment_and_preamble_do_not_swallow_entries(self):
        bib = (
            '@string{acm = "ACM Press"}\n'
            "@comment{generated, do not edit}\n"
            '@preamble{"\\\\newcommand{\\\\x}{y}"}\n'
            "@article{Real2024,\n"
            "  title = {Real Title},\n"
            "  year = {2024}\n"
            "}\n"
            "@book{Other2023, title = {Other}}\n"
        )
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "references.bib"
            path.write_text(bib, encoding="utf-8")
            entries = load_bib_entries(path)
        self.assertEqual(
            [(entry.entry_type, entry.key) for entry in entries],
            [("article", "Real2024"), ("book", "Other2023")],
        )
        self.assertEqual(entries[0].fields["title"], "Real Title")

    def test_parenthesized_directives_do_not_swallow_entries(self):
        bib = (
            '@string(acm = "ACM {Press}")\n'
            "@comment(generated, do not edit)\n"
            "@article{Real2024, title = {Real Title}, publisher = acm}\n"
            "@book{Other2023, title = {Other}}\n"
        )
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "references.bib"
            path.write_text(bib, encoding="utf-8")
            entries = load_bib_entries(path)
        self.assertEqual(
            [(entry.entry_type, entry.key) for entry in entries],
            [("article", "Real2024"), ("book", "Other2023")],
        )
        self.assertEqual(entries[0].fields["publisher"], "ACM {Press}")


if __name__ == "__main__":
    unittest.main()
