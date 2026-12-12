#!/usr/bin/env python3
"""Non-string title/year fields must not stringify into scaffolded pages.

``canonical_url`` already ignores a null/number/list url or doi in a
malformed references payload instead of publishing ``None`` or
``https://doi.org/True``.  The scaffold templates still ran ``str()``
over title and year, so a null title scaffolded ``title: "None"`` and
a list title landed in the metadata notes as ``"['x']"`` -- invented
bibliographic data a reader would take for the paper's real title.
A numeric year is real data and keeps its spelling.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


class ScaffoldNonstringFieldTests(unittest.TestCase):
    def test_null_and_list_title_scaffold_empty(self):
        page = scaffold_paper.build_paper_template(
            "K1", {"title": None, "year": "2020"})
        self.assertIn('title: ""', page)
        self.assertNotIn("None", page)
        metadata = scaffold_paper.build_metadata_template(
            "K1", {"title": ["x"]})
        self.assertNotIn("['x']", metadata)

    def test_numeric_title_is_not_a_year(self):
        page = scaffold_paper.build_paper_template("K1", {"title": 2020})
        self.assertIn('title: ""', page)
        metadata = scaffold_paper.build_metadata_template("K1", {"title": 2020})
        self.assertNotIn("2020", metadata)

    def test_bool_year_scaffolds_empty_but_numeric_year_kept(self):
        page = scaffold_paper.build_paper_template(
            "K1", {"title": "T", "year": True})
        self.assertIn('year: ""', page)
        page = scaffold_paper.build_paper_template(
            "K1", {"title": "T", "year": 2020})
        self.assertIn('year: "2020"', page)

    def test_string_fields_unchanged(self):
        page = scaffold_paper.build_paper_template(
            "K1", {"title": "Real Title", "year": "2020"})
        self.assertIn('title: "Real Title"', page)
        self.assertIn('year: "2020"', page)


if __name__ == "__main__":
    unittest.main()
