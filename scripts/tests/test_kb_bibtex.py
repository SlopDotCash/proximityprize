"""BibTeX @string/@comment handling in the KB bibliography parser."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

from common import load_bib_entries  # noqa: E402


class BibtexStringTests(unittest.TestCase):
    def entries(self, bib):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "references.bib"
            path.write_text(bib, encoding="utf-8")
            return load_bib_entries(path)

    def test_string_macro_is_not_an_entry_and_expands(self):
        entries = self.entries(
            "@string{jacm = {Journal of the ACM}}\n"
            "@article{real2020,\n"
            "  author = {Doe, Jane},\n"
            "  title = {Real},\n"
            "  journal = jacm,\n"
            "  year = {2020}\n"
            "}\n"
            "@book{other2021, author = {Roe, Richard},"
            " title = {Other}, year = {2021}}\n"
        )
        self.assertEqual([entry.key for entry in entries],
                         ["real2020", "other2021"])
        self.assertEqual(entries[0].fields["journal"], "Journal of the ACM")
        self.assertEqual(entries[0].to_json()["venue"], "Journal of the ACM")

    def test_comment_and_preamble_are_not_entries(self):
        entries = self.entries(
            "@comment{this {is} not an entry}\n"
            '@preamble{"\\\\newcommand{\\\\x}[1]{#1}"}\n'
            "@misc{real2020, title = {Real}, year = {2020}}\n"
        )
        self.assertEqual([entry.key for entry in entries], ["real2020"])

    def test_concatenated_values_expand_macros(self):
        entries = self.entries(
            "@string{proc = {Proceedings of}}\n"
            "@inproceedings{real2020,\n"
            "  title = {Real},\n"
            "  booktitle = proc # { STOC},\n"
            "  year = 2020\n"
            "}\n"
        )
        self.assertEqual(entries[0].fields["booktitle"],
                         "Proceedings of STOC")
        self.assertEqual(entries[0].fields["year"], "2020")


if __name__ == "__main__":
    unittest.main()
