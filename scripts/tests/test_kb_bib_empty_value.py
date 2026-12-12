import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import load_bib_entries  # noqa: E402


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class EmptyFieldValueTests(unittest.TestCase):
    def test_missing_value_before_comma_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no value"):
            load("@misc{ok, title = , year = {2020}}\n")

    def test_missing_value_at_entry_end_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "no value"):
            load("@misc{ok, title = }\n")

    def test_explicitly_empty_values_still_load(self):
        entries = load('@misc{ok, title = {}, note = ""}\n')
        self.assertEqual(entries[0].fields["title"], "")
        self.assertEqual(entries[0].fields["note"], "")


if __name__ == "__main__":
    unittest.main()
