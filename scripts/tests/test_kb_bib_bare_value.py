import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import load_bib_entries, parse_bib_fields


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class BareValueTests(unittest.TestCase):
    def test_multi_word_bare_value_rejected(self):
        with self.assertRaisesRegex(ValueError, "single token"):
            load("@misc{k, title = hello world, year = {2020}}\n")

    def test_two_number_bare_value_rejected(self):
        with self.assertRaisesRegex(ValueError, "single token"):
            load("@misc{k, year = 2020 2021}\n")

    def test_double_equals_rejected(self):
        with self.assertRaisesRegex(ValueError, "single token"):
            load("@misc{k, title == {A}}\n")

    def test_single_token_bare_values_unchanged(self):
        entries = load("@misc{k, year = 2020, month = oct, volume = 1-2}\n")
        self.assertEqual(entries[0].fields["year"], "2020")
        self.assertEqual(entries[0].fields["month"], "October")
        self.assertEqual(entries[0].fields["volume"], "1-2")


if __name__ == "__main__":
    unittest.main()
