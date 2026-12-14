"""A FIFO squatting on a generated JSON path must not hang the kb loaders.

The loaders guarded only with ``exists()`` before ``read_text``, and
opening a FIFO blocks until a writer appears, so extract/scaffold/lint/
review_context hung forever instead of refusing like they do for a
malformed export. Non-regular paths now raise the regenerate hint;
a symlink to a regular file still loads.
"""
import json
import os
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations
import lint
import review_context
import scaffold_paper


@unittest.skipUnless(hasattr(os, "mkfifo"), "needs os.mkfifo")
class GeneratedJsonFifoTests(unittest.TestCase):
    def fifo(self, directory, name):
        path = Path(directory) / name
        os.mkfifo(path)
        return path

    def test_references_fifo_refused_by_all_loaders(self):
        with tempfile.TemporaryDirectory() as tmp:
            refs = self.fifo(tmp, "references.json")
            bib = Path(tmp) / "x.bib"
            for load in (extract_lean_citations.load_reference_keys,
                         lint.load_reference_keys):
                with self.assertRaisesRegex(ValueError, "not a regular file"):
                    load(refs, bib)
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                scaffold_paper.load_entries(refs, bib)
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                review_context.load_json(refs)

    def test_citations_fifo_refused_not_treated_as_absent(self):
        with tempfile.TemporaryDirectory() as tmp:
            cites = self.fifo(tmp, "lean-citations.json")
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                lint.load_cited_keys(cites)

    def test_symlink_to_regular_file_still_loads(self):
        with tempfile.TemporaryDirectory() as tmp:
            real = Path(tmp) / "real.json"
            real.write_text(json.dumps({"entries": {"A2020": {}}}),
                            encoding="utf-8")
            link = Path(tmp) / "references.json"
            link.symlink_to(real)
            bib = Path(tmp) / "x.bib"
            self.assertEqual(
                extract_lean_citations.load_reference_keys(link, bib),
                ["A2020"])
            self.assertEqual(lint.load_reference_keys(link, bib), {"A2020"})
            self.assertEqual(scaffold_paper.load_entries(link, bib),
                             {"A2020": {}})
            self.assertEqual(review_context.load_json(link),
                             {"entries": {"A2020": {}}})


if __name__ == "__main__":
    unittest.main()
