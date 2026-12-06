"""Tests for escaped braces in BibTeX field values."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class BibEscapedBracesTests(unittest.TestCase):
    def test_escaped_brace_does_not_swallow_following_fields_or_entries(self):
        bib = (
            r"@article{k, title={a \{ b}, year={2020}}" + "\n"
            r"@article{k2, title={Next}, year={2021}}" + "\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "refs.bib"
            path.write_text(bib, encoding="utf-8")
            entries = common.load_bib_entries(path)
        self.assertEqual([entry.key for entry in entries], ["k", "k2"])
        self.assertEqual(entries[0].fields["year"], "2020")
        self.assertEqual(entries[1].fields["title"], "Next")


if __name__ == "__main__":
    unittest.main()
