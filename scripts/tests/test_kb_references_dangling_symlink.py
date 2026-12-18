"""A dangling references.json symlink must not fall back to the stale .bib.

Both loaders refuse a non-regular export instead of silently falling
back, but exists() is false for a dangling link, so the guard never ran
and the bibliography beside it was used as if the export were absent.
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_lean_citations
import scaffold_paper


class DanglingReferencesSymlinkTests(unittest.TestCase):
    def _dangling(self, tmp: str) -> tuple[Path, Path]:
        references = Path(tmp) / "references.json"
        references.symlink_to(Path(tmp) / "deleted-export.json")
        bib = Path(tmp) / "references.bib"
        bib.write_text(
            "@article{doe2026, title={T}, author={Doe}, year={2026}}\n",
            encoding="utf-8",
        )
        return references, bib

    def test_scaffold_refuses_dangling_references_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            references, bib = self._dangling(tmp)
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                scaffold_paper.load_entries(references, bib)

    def test_extract_refuses_dangling_references_link(self):
        with tempfile.TemporaryDirectory() as tmp:
            references, bib = self._dangling(tmp)
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                extract_lean_citations.load_reference_keys(references, bib)


if __name__ == "__main__":
    unittest.main()
