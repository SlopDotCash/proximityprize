"""A paper may point at its metadata file whatever case its name uses.

lint_source_metadata and review_context accept ``METADATA.YML`` /
``Metadata.Yaml`` as the metadata file, but lint_paper_pages compared
the resolved name case-sensitively and reported the page's own
source_metadata pointer as pointing at the wrong file.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = """---
bibkey: K
source_metadata: ../sources/K/{name}
---

## At A Glance

## What ArkLib Uses From This Paper

## Main ArkLib Touchpoints

## Source Access
"""


class SourceMetadataCaseTests(unittest.TestCase):
    def errors_for(self, name):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            sources = root / "docs" / "kb" / "sources"
            (sources / "K").mkdir(parents=True)
            papers.mkdir(parents=True)
            (sources / "K" / name).write_text("bibkey: K\n", encoding="utf-8")
            (papers / "K.md").write_text(PAGE.format(name=name), encoding="utf-8")
            with mock.patch.object(lint, "REPO_ROOT", root), \
                    mock.patch.object(lint, "PAPERS_DIR", papers), \
                    mock.patch.object(lint, "SOURCES_DIR", sources):
                errors, _warnings, _keys = lint.lint_paper_pages({"K"})
            return errors

    def test_metadata_name_case_variants_accepted(self):
        for name in ("metadata.yml", "metadata.yaml", "METADATA.YML",
                     "Metadata.Yaml"):
            with self.subTest(name=name):
                self.assertEqual(self.errors_for(name), [])

    def test_wrong_file_still_rejected(self):
        errors = self.errors_for("notes.yml")
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("does not point at K's own metadata", errors[0])


if __name__ == "__main__":
    unittest.main()
