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


class EmptyBibKeyTests(unittest.TestCase):
    def test_entry_with_fields_but_no_key_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "empty key"):
            load("@misc{, title={Lost}}\n@misc{ok, title={Kept}}\n")

    def test_fieldless_entry_with_no_key_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "empty key"):
            load("@misc{}\n@misc{ok, title={Kept}}\n")

    def test_keyed_entries_still_load(self):
        entries = load("@misc{ok, title={Kept}}\n@misc{also-ok}\n")
        self.assertEqual([e.key for e in entries], ["ok", "also-ok"])


if __name__ == "__main__":
    unittest.main()
