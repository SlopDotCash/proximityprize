"""A --bib file outside the repo must not crash build_payload."""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

KB = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB))
spec = importlib.util.spec_from_file_location("sync_from_bib", KB / "sync_from_bib.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)

BIB = "@misc{doe2026, author = {Doe, Jane}, title = {A Paper}, year = {2026}}\n"


class BuildPayload(unittest.TestCase):
    def test_bib_outside_repo_keeps_its_path_as_label(self):
        with tempfile.TemporaryDirectory() as directory:
            bib = Path(directory) / "refs.bib"
            bib.write_text(BIB, encoding="utf-8")
            payload = sync.build_payload(bib)
            self.assertEqual(payload["count"], 1)
            self.assertEqual(payload["source_bib"], bib.as_posix())

    def test_bib_inside_repo_stays_repo_relative(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            bib = root / "website" / "references.bib"
            bib.parent.mkdir(parents=True)
            bib.write_text(BIB, encoding="utf-8")
            original = sync.REPO_ROOT
            sync.REPO_ROOT = root
            try:
                payload = sync.build_payload(bib)
            finally:
                sync.REPO_ROOT = original
            self.assertEqual(payload["source_bib"], "website/references.bib")


if __name__ == "__main__":
    unittest.main()
