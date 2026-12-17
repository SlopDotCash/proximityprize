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


class KeyCharTests(unittest.TestCase):
    def test_brace_in_key_rejected_not_truncated(self):
        with self.assertRaisesRegex(ValueError, "structural character"):
            load("@misc{ke{y}, title={T}}\n@misc{ok, title={Kept}}\n")

    def test_equals_and_quote_in_key_rejected(self):
        with self.assertRaisesRegex(ValueError, "structural character"):
            load("@misc{key=val, title={T}}\n")
        with self.assertRaisesRegex(ValueError, "structural character"):
            load('@misc{"key", title={T}}\n')

    def test_ordinary_keys_unchanged(self):
        entries = load("@misc{Smith:2020-a_b.c, title={T}}\n@misc{ok}\n")
        self.assertEqual([e.key for e in entries], ["Smith:2020-a_b.c", "ok"])


if __name__ == "__main__":
    unittest.main()
