"""A campaign addendum's lazy continuation lines must survive regeneration.

Markdown blockquotes allow lazy continuation: a paragraph line inside
the quote need not repeat the ">" marker. extract_campaign_addenda kept
only contiguous ">"-prefixed runs, so an addendum written as

    > **Campaign addendum** (2026-12-01): first line
    wrapped second line

lost its second line on regeneration -- the hand-maintained note the
carry-forward exists to preserve, silently truncated.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "residual_census", SCRIPTS / "residual_census.py")
census = importlib.util.module_from_spec(spec)
spec.loader.exec_module(census)


class LazyAddendumTest(unittest.TestCase):
    def extract(self, text):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "ledger.md"
            path.write_text(text, encoding="utf-8")
            return census.extract_campaign_addenda(path)

    def test_lazy_continuation_line_is_carried_forward(self):
        blocks = self.extract(
            "# Ledger\n\n"
            "> **Campaign addendum** (2026-12-01): first line\n"
            "wrapped second line\n"
            "\n"
            "## Summary\n")
        self.assertEqual(len(blocks), 1)
        self.assertIn("wrapped second line", blocks[0])

    def test_generated_blocks_end_lazy_paragraph(self):
        for next_line in ("## Summary", "- Generated row", "---", "~~~text"):
            with self.subTest(next_line=next_line):
                note = "> **Campaign addendum**: note"
                self.assertEqual(self.extract(note + "\n" + next_line + "\n"), [note])

    def test_paragraph_after_blank_line_is_not_swallowed(self):
        blocks = self.extract(
            "> **Campaign addendum**: note\n"
            "\n"
            "Ordinary paragraph.\n")
        self.assertEqual(blocks, ["> **Campaign addendum**: note"])


if __name__ == "__main__":
    unittest.main()
