"""An indented campaign addendum must survive census regeneration.

Markdown allows up to three leading spaces before a blockquote marker, so
a hand-maintained addendum written as ` > **Campaign addendum ...**`
renders as the same blockquote.  `extract_campaign_addenda` only recognised
lines starting exactly with `>`, so regenerating the wiki ledger silently
erased such an addendum — the exact loss the carry-forward exists to
prevent.
"""

from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import residual_census


class IndentedAddendumTest(unittest.TestCase):
    def extract(self, text):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "ledger.md"
            path.write_text(text, encoding="utf-8")
            return residual_census.extract_campaign_addenda(path)

    def test_indented_addendum_is_carried_forward(self):
        blocks = self.extract(
            "# Ledger\n\n"
            " > **Campaign addendum (2026-12-01)**\n"
            " > hand-maintained note\n"
            "\n"
            "generated summary\n")
        self.assertEqual(len(blocks), 1)
        self.assertIn("Campaign addendum", blocks[0])
        self.assertIn("hand-maintained note", blocks[0])

    def test_plain_addendum_still_carried_and_others_dropped(self):
        blocks = self.extract(
            "> **Campaign addendum (2026-12-01)**\n"
            "> note\n"
            "\n"
            "> **Regeneration note**\n"
            "> dropped\n")
        self.assertEqual(len(blocks), 1)
        self.assertIn("note", blocks[0])


if __name__ == "__main__":
    unittest.main()
