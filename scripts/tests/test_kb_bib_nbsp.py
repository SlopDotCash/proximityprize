#!/usr/bin/env python3
"""A non-breaking space in a BibTeX field is content, not whitespace.

normalize_space used Python's Unicode-aware \\s, so a title's
U+00A0 (deliberately non-breaking, e.g. "Theorem\\u00a01") was
collapsed to a plain space in the exported references.json.
BibTeX whitespace is space/tab/newline; other Unicode spaces are
field content.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import load_bib_entries, normalize_space


class BibNbspTests(unittest.TestCase):
    def test_nbsp_preserved_in_title(self):
        with tempfile.TemporaryDirectory() as tmp:
            bib = Path(tmp) / "references.bib"
            bib.write_text(
                "@misc{a, title={Theorem\u00a01 and\u2003more}}\n",
                encoding="utf-8")
            entry = load_bib_entries(bib)[0]
            self.assertEqual(entry.fields["title"],
                             "Theorem\u00a01 and\u2003more")

    def test_ascii_whitespace_still_collapsed(self):
        self.assertEqual(normalize_space("  A \t\n  B  "), "A B")


if __name__ == "__main__":
    unittest.main()
