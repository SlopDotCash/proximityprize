import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import audit_probe_retention


class ReferenceTargetsTest(unittest.TestCase):
    BY_NAME = {"foo.py": ["scripts/probes/foo.py"]}

    def test_sentence_final_mention_counts(self):
        self.assertEqual(
            audit_probe_retention.reference_targets("See foo.py.", self.BY_NAME),
            {"scripts/probes/foo.py"},
        )

    def test_ellipsis_mention_counts(self):
        self.assertEqual(
            audit_probe_retention.reference_targets("See foo.py...", self.BY_NAME),
            {"scripts/probes/foo.py"},
        )

    def test_plain_mention_counts(self):
        self.assertEqual(
            audit_probe_retention.reference_targets("run `foo.py` now", self.BY_NAME),
            {"scripts/probes/foo.py"},
        )


if __name__ == "__main__":
    unittest.main()
