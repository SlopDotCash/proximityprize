"""Tests for duplicate BibTeX keys in the KB bibliography export."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import sync_from_bib
from common import load_bib_entries


class DuplicateBibKeyTests(unittest.TestCase):
    def build(self, text: str) -> dict[str, object]:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bib = root / "references.bib"
            bib.write_text(text, encoding="utf-8")
            with mock.patch.object(sync_from_bib, "REPO_ROOT", root):
                return sync_from_bib.build_payload(bib)

    def test_duplicate_keys_are_rejected_instead_of_collapsing(self):
        text = (
            "@article{Smith2020, title = {First}, year = {2020}}\n"
            "@article{Smith2020, title = {Second}, year = {2020}}\n"
        )
        with self.assertRaisesRegex(ValueError, "Duplicate BibTeX key.*Smith2020"):
            self.build(text)

    def test_distinct_keys_keep_count_in_sync_with_entries(self):
        text = (
            "@article{Smith2020, title = {First}, year = {2020}}\n"
            "@article{Jones2021, title = {Second}, year = {2021}}\n"
        )
        payload = self.build(text)
        self.assertEqual(payload["count"], 2)
        self.assertEqual(len(payload["entries"]), 2)


def load(text):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "references.bib"
        path.write_text(text, encoding="utf-8")
        return load_bib_entries(path)


class DuplicateBibKeys(unittest.TestCase):
    """The shared loader itself rejects duplicate keys (all callers benefit)."""

    def test_duplicate_entry_key_is_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate BibTeX key.*same"):
            load("@article{same, title={First}, year={2020}}\n@book{same, title={Second}, year={2021}}\n")

    def test_distinct_keys_still_load(self):
        entries = load("@article{one, title={First}, year={2020}}\n@book{two, title={Second}, year={2021}}\n")
        self.assertEqual([e.key for e in entries], ["one", "two"])


if __name__ == "__main__":
    unittest.main()
