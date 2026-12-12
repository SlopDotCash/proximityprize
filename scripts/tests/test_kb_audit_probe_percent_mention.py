"""Tests for percent-encoded evidence mentions in the probe audit."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import audit_probe_retention as apr


class PercentMentionTests(unittest.TestCase):
    def test_percent_encoded_space_mention_counts(self):
        by_name = {"my probe.py": ["scripts/probes/my probe.py"]}
        targets = apr.reference_targets(
            "see [probe](scripts/probes/my%20probe.py) for details", by_name
        )
        self.assertEqual(targets, {"scripts/probes/my probe.py"})

    def test_percent_encoded_mention_stays_path_qualified(self):
        by_name = {
            "my probe.py": [
                "scripts/probes/a/my probe.py",
                "scripts/probes/b/my probe.py",
            ]
        }
        targets = apr.reference_targets(
            "see scripts/probes/a/my%20probe.py", by_name
        )
        self.assertEqual(targets, {"scripts/probes/a/my probe.py"})


if __name__ == "__main__":
    unittest.main()
