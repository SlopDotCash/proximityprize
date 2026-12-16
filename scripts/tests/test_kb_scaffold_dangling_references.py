"""A dangling references.json symlink is a broken export, not an absent one.

``load_entries`` guarded the generated references.json with ``exists()``
alone, so a dangling symlink at that path reported False and scaffolding
silently fell back to the .bib -- the fallback the FIFO/device refusal in
the same function exists to avoid. The broken export stayed in place
unreported while pages scaffolded from the fallback source.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


class ScaffoldDanglingReferencesTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.bib = self.root / "references.bib"
        self.bib.write_text(
            "@article{K2020, title={T}, year={2020}}\n", encoding="utf-8")
        self.references = self.root / "references.json"

    def test_dangling_symlink_is_refused_not_a_bib_fallback(self):
        self.references.symlink_to(self.root / "gone.json")
        with self.assertRaisesRegex(ValueError, "not a regular file"):
            scaffold_paper.load_entries(self.references, self.bib)

    def test_absent_references_json_still_falls_back_to_bib(self):
        entries = scaffold_paper.load_entries(self.references, self.bib)
        self.assertEqual(sorted(entries), ["K2020"])

    def test_symlink_to_a_real_export_still_loads(self):
        target = self.root / "export.json"
        target.write_text(
            '{"entries": {"K2020": {"title": "T"}}}', encoding="utf-8")
        self.references.symlink_to(target)
        entries = scaffold_paper.load_entries(self.references, self.bib)
        self.assertEqual(entries["K2020"]["title"], "T")


if __name__ == "__main__":
    unittest.main()
