import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))

import common


class BibConcatenationTests(unittest.TestCase):
    def test_braced_concatenation_keeps_following_fields(self):
        fields = common.parse_bib_fields(
            "title = {Foo } # {Bar}, author = {Smith, Ann}, year = {2026}"
        )
        self.assertEqual(fields["title"], "Foo Bar")
        self.assertEqual(fields["author"], "Smith, Ann")
        self.assertEqual(fields["year"], "2026")

    def test_quoted_concatenation_with_bare_part(self):
        fields = common.parse_bib_fields('journal = "Proc. " # suffix, year = 2026')
        self.assertEqual(fields["journal"], "Proc. suffix")
        self.assertEqual(fields["year"], "2026")

    def test_load_bib_entries_concatenated_title(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "refs.bib"
            path.write_text(
                "@article{smith2026,\n"
                "  title = {Foo } # {Bar},\n"
                "  author = {Smith, Ann},\n"
                "  year = {2026}\n"
                "}\n",
                encoding="utf-8",
            )
            entries = common.load_bib_entries(path)
        self.assertEqual(len(entries), 1)
        self.assertEqual(entries[0].fields["title"], "Foo Bar")
        self.assertEqual(entries[0].fields["author"], "Smith, Ann")
        self.assertEqual(entries[0].fields["year"], "2026")


if __name__ == "__main__":
    unittest.main()
