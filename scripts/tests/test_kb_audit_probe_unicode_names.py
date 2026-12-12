"""Reference mentions of Unicode/'+' evidence filenames must count.

The mention token pattern was ASCII-only, so a mention of ``café.py``
or ``probe_a+b.py`` was split into fragments that never matched the
by-name lookup, undercounting direct references in the retention
inventory.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import audit_probe_retention


class UnicodeReferenceTargetsTest(unittest.TestCase):
    BY_NAME = {
        "café.py": ["scripts/probes/café.py"],
        "probe_a+b.py": ["scripts/probes/probe_a+b.py"],
        "foo.py": ["scripts/probes/foo.py"],
    }

    def test_unicode_filename_mention_counts(self):
        self.assertEqual(
            audit_probe_retention.reference_targets(
                "see café.py for details", self.BY_NAME),
            {"scripts/probes/café.py"})

    def test_plus_filename_mention_counts(self):
        self.assertEqual(
            audit_probe_retention.reference_targets(
                "run `probe_a+b.py` now", self.BY_NAME),
            {"scripts/probes/probe_a+b.py"})

    def test_sentence_punctuation_still_stripped(self):
        self.assertEqual(
            audit_probe_retention.reference_targets(
                "See foo.py, and café.py.", self.BY_NAME),
            {"scripts/probes/foo.py", "scripts/probes/café.py"})


if __name__ == "__main__":
    unittest.main()
