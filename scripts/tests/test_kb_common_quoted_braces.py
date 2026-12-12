"""Quoted BibTeX values may contain braced quote characters."""
import importlib.util
import sys
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "kb_common", Path(__file__).resolve().parents[1] / "kb" / "common.py"
)
common = importlib.util.module_from_spec(spec)
# dataclasses resolve string annotations through sys.modules.
sys.modules[spec.name] = common
spec.loader.exec_module(common)


class BibQuotedBraces(unittest.TestCase):
    def test_braced_quotes_do_not_end_quoted_value_or_swallow_fields(self):
        text = (
            '@article{first, title = "The {"}quoted{"} word", year = {2026}}\n'
            '@article{second, title = {The "quoted" word}, year = {2027}}\n'
        )
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "references.bib"
            path.write_text(text, encoding="utf-8")
            entries = common.load_bib_entries(path)
        self.assertEqual([entry.key for entry in entries], ["first", "second"])
        self.assertEqual(entries[0].fields["title"], 'The {"}quoted{"} word')
        self.assertEqual(entries[0].fields["year"], "2026")
        self.assertEqual(entries[1].fields["title"], 'The "quoted" word')
        self.assertEqual(entries[1].fields["year"], "2027")


if __name__ == "__main__":
    unittest.main()
