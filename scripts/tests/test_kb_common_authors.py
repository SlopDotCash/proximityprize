"""Braced corporate authors are one author, not two unbalanced halves."""
import importlib.util
from pathlib import Path
import sys
import unittest

spec = importlib.util.spec_from_file_location(
    "kb_common", Path(__file__).resolve().parents[1] / "kb" / "common.py")
common = importlib.util.module_from_spec(spec)
# dataclasses resolve string annotations through sys.modules.
sys.modules[spec.name] = common
spec.loader.exec_module(common)


class SplitAuthors(unittest.TestCase):
    def test_braced_corporate_author_is_not_split(self):
        entry = common.BibEntry(
            key="corp", entry_type="misc",
            fields={"author": "{Smith and Wesson} and Doe, Jane"})
        self.assertEqual(entry.to_json()["authors"],
                         ["{Smith and Wesson}", "Doe, Jane"])

    def test_plain_and_accented_authors_still_split(self):
        self.assertEqual(
            common.split_authors(r'B{\"u}nz, Benedikt and Chiesa, Alessandro'),
            [r'B{\"u}nz, Benedikt', "Chiesa, Alessandro"])
        self.assertEqual(common.split_authors(""), [])


if __name__ == "__main__":
    unittest.main()
