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


class WhitespaceKeyTests(unittest.TestCase):
    def test_key_with_internal_space_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "whitespace"):
            load("@misc{my key, title={T}}\n")

    def test_fieldless_key_with_space_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "whitespace"):
            load("@misc{my key}\n")

    def test_surrounding_whitespace_is_still_trimmed(self):
        entries = load("@misc{  ok  , title={T}}\n")
        self.assertEqual([e.key for e in entries], ["ok"])


if __name__ == "__main__":
    unittest.main()
