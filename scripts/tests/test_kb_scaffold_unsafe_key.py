#!/usr/bin/env python3
"""One unsafe BibTeX key must not abort scaffolding for every other key.

BibTeX keys may contain `/` (e.g. a DOI-shaped key `doi:10.1000/xyz`),
which cannot become a paper-page filename. `scaffold_missing` let the
ValueError from that one key propagate: keys sorted before it were
already written, keys after it never scaffolded, and `regenerate.py`
failed after publishing the generated indexes — leaving a half-scaffolded
KB and no stubs at all on every rerun until the key is renamed. Skip the
unsafe key with a warning and scaffold the rest.
"""
import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldUnsafeKeyTests(unittest.TestCase):
    def test_unsafe_key_skipped_others_scaffolded(self):
        keys = ["Aaa2020", "doi:10.1000/xyz", "Zzz2020"]
        entries = {key: {"title": "T", "year": "2020", "url": ""}
                   for key in keys}
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            stderr = io.StringIO()
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources), \
                    contextlib.redirect_stderr(stderr):
                written = scaffold_paper.scaffold_missing(keys, entries)
            self.assertTrue((papers / "Aaa2020.md").exists())
            self.assertTrue((papers / "Zzz2020.md").exists())
            self.assertTrue((sources / "Zzz2020" / "metadata.yml").exists())
            self.assertEqual(len(written), 4)
            self.assertIn("doi:10.1000/xyz", stderr.getvalue())


if __name__ == "__main__":
    unittest.main()
