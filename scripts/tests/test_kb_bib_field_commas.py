"""BibTeX fields must be comma-separated.

The field parser skipped commas wherever they appeared, so a missing
comma between fields (``title={A} year={2020}``), a leading comma, and
a doubled comma all catalogued silently even though BibTeX rejects
each of them -- the same silent-acceptance class the junk-token and
missing-``=`` checks already guard. A trailing comma stays valid.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common


class BibFieldCommaTests(unittest.TestCase):
    def load(self, text):
        with tempfile.NamedTemporaryFile(
                "w", suffix=".bib", delete=False) as handle:
            handle.write(text)
            path = Path(handle.name)
        self.addCleanup(path.unlink)
        return common.load_bib_entries(path)

    def test_missing_comma_rejected(self):
        with self.assertRaises(ValueError):
            self.load("@article{k, title={A} year={2020}}")

    def test_leading_comma_rejected(self):
        with self.assertRaises(ValueError):
            self.load("@article{k,, title={A}}")

    def test_double_comma_rejected(self):
        with self.assertRaises(ValueError):
            self.load("@article{k, title={A},, year={2020}}")

    def test_trailing_comma_still_valid(self):
        entries = self.load("@article{k, title={A}, year={2020},}")
        self.assertEqual(entries[0].fields,
                         {"title": "A", "year": "2020"})


if __name__ == "__main__":
    unittest.main()
