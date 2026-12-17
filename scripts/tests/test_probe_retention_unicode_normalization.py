"""Evidence mentions match filenames across Unicode normalization forms.

A filename stored composed (NFC, ``café.py``) mentioned decomposed
(NFD, as macOS and some editors write it), or the reverse, is the same
mention; comparing the raw spellings reported the evidence file as
unreferenced in both directions.
"""
from pathlib import Path
import sys
import unicodedata
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import audit_probe_retention as retention


class UnicodeNormalizationMentionTest(unittest.TestCase):
    def test_decomposed_mention_of_composed_filename(self):
        composed = "scripts/probes/café.py"
        decomposed = unicodedata.normalize("NFD", composed)
        self.assertNotEqual(composed, decomposed)
        targets = retention.reference_targets(
            f"see {decomposed}", {"café.py": [composed]})
        self.assertEqual(targets, {composed})

    def test_composed_mention_of_decomposed_filename(self):
        decomposed = unicodedata.normalize(
            "NFD", "scripts/probes/café.py")
        composed = unicodedata.normalize("NFC", decomposed)
        basename = unicodedata.normalize("NFD", "café.py")
        targets = retention.reference_targets(
            f"see {composed}", {basename: [decomposed]})
        self.assertEqual(targets, {decomposed})

    def test_other_file_still_unreferenced(self):
        composed = "scripts/probes/café.py"
        targets = retention.reference_targets(
            "see scripts/probes/other.py", {"café.py": [composed]})
        self.assertEqual(targets, set())


if __name__ == "__main__":
    unittest.main()
