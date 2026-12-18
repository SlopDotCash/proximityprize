"""Bibliography export refuses keys that differ only in case.

Classic BibTeX compares citation keys case-insensitively and keeps only
one of two entries whose keys differ only in case. ``build_payload``
only refused exact repeats, so ``Doe2026`` beside ``doe2026`` exported
both entries, cataloguing one BibTeX silently discards.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
KB = SCRIPTS / "kb"
sys.path.insert(0, str(KB))
spec = importlib.util.spec_from_file_location("sync_from_bib", KB / "sync_from_bib.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)


def payload_for(text):
    with tempfile.TemporaryDirectory() as directory:
        bib = Path(directory) / "refs.bib"
        bib.write_text(text, encoding="utf-8")
        return sync.build_payload(bib)


class CaseDuplicateKeys(unittest.TestCase):
    def test_keys_differing_only_in_case_are_duplicates(self):
        with self.assertRaises(ValueError) as caught:
            payload_for(
                "@misc{Doe2026, author = {Doe, Jane}, title = {One}, year = {2026}}\n"
                "@misc{doe2026, author = {Doe, Jane}, title = {Two}, year = {2026}}\n")
        self.assertIn("doe2026", str(caught.exception))

    def test_distinct_keys_still_export(self):
        payload = payload_for(
            "@misc{doe2026, author = {Doe, Jane}, title = {One}, year = {2026}}\n"
            "@misc{roe2026, author = {Roe, Jane}, title = {Two}, year = {2026}}\n")
        self.assertEqual(payload["count"], 2)
        self.assertEqual(sorted(payload["entries"]), ["doe2026", "roe2026"])


if __name__ == "__main__":
    unittest.main()
