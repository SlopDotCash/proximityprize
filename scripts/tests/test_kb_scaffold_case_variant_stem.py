"""A case-variant page/source dir must not be duplicated by scaffolding.

`_existing_spelling` matched an existing page by exact stem (only the
`.md` suffix was case-insensitive), so with `k.md` present, scaffolding
key `K` created `K.md` beside it -- two paths that collide on
case-insensitive filesystems, while KB lint/review match the stem
exactly and never recognised `k.md` as the page for `K`.  The same held
for a `sources/k/` directory beside the `sources/K/` one scaffolding
would create.  Refuse with a rename hint instead of duplicating.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldCaseVariantTests(unittest.TestCase):
    def scaffold(self, papers, sources, key="K"):
        with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
            return scaffold_paper.scaffold_key(key, {"title": "T"})

    def test_case_variant_page_is_refused_and_nothing_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            papers.mkdir()
            sources.mkdir()
            (papers / "k.md").write_text("existing\n", encoding="utf-8")
            with self.assertRaises(FileExistsError):
                self.scaffold(papers, sources)
            self.assertEqual([p.name for p in papers.iterdir()], ["k.md"])
            self.assertEqual(list(sources.iterdir()), [])

    def test_case_variant_source_dir_is_refused_before_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            papers.mkdir()
            (sources / "k").mkdir(parents=True)
            with self.assertRaises(FileExistsError):
                self.scaffold(papers, sources)
            self.assertEqual(list(papers.iterdir()), [])

    def test_exact_stem_uppercase_suffix_still_recognised(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            papers.mkdir()
            sources.mkdir()
            (papers / "K.MD").write_text("existing\n", encoding="utf-8")
            written = self.scaffold(papers, sources)
            self.assertNotIn(papers / "K.md", written)
            self.assertEqual([p.name for p in papers.iterdir()], ["K.MD"])


if __name__ == "__main__":
    unittest.main()
