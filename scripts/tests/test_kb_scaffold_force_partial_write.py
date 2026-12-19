"""A forced scaffold must not overwrite the page if metadata cannot follow.

With a read-only metadata file, scaffold_key(force=True) rewrote the
paper page with a stub first and only then failed on the metadata
write, leaving a half-scaffolded key whose original page was gone.
Both targets are now checked writable before either is written.
"""
import os
import stat
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


@unittest.skipIf(os.geteuid() == 0, "root ignores file writability")
class ScaffoldForcePartialWriteTests(unittest.TestCase):
    def test_readonly_metadata_leaves_page_untouched(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            sources = root / "sources"
            (sources / "K").mkdir(parents=True)
            papers.mkdir()
            page = papers / "K.md"
            page.write_text("original page\n", encoding="utf-8")
            metadata = sources / "K" / "metadata.yml"
            metadata.write_text("original metadata\n", encoding="utf-8")
            metadata.chmod(stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
            try:
                with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                        mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                    with self.assertRaises(FileExistsError):
                        scaffold_paper.scaffold_key(
                            "K", {"title": "Paper", "year": "2020"}, force=True)
            finally:
                metadata.chmod(stat.S_IRUSR | stat.S_IWUSR)
            self.assertEqual(page.read_text(encoding="utf-8"), "original page\n")
            self.assertEqual(
                metadata.read_text(encoding="utf-8"), "original metadata\n")


if __name__ == "__main__":
    unittest.main()
