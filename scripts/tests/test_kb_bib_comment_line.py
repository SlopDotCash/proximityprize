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


class CommentLineFormTests(unittest.TestCase):
    def test_entry_mentioned_in_line_comment_is_not_catalogued(self):
        entries = load(
            "@comment @misc{fake, title={No}}\n"
            "@misc{real, title={Yes}}\n"
        )
        self.assertEqual([e.key for e in entries], ["real"])

    def test_braced_comment_still_skipped(self):
        entries = load("@comment{generated}\n@misc{real, title={Yes}}\n")
        self.assertEqual([e.key for e in entries], ["real"])

    def test_comment_at_eof_without_newline(self):
        entries = load("@misc{real, title={Yes}}\n@comment trailing note")
        self.assertEqual([e.key for e in entries], ["real"])


if __name__ == "__main__":
    unittest.main()
