"""Tests for probe-retention evidence scope matching."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import audit_probe_retention


class AuditProbeRetentionTests(unittest.TestCase):
    def test_evidence_directories_and_exact_file_match(self):
        self.assertTrue(audit_probe_retention.is_evidence_path("scripts/probes/x.py"))
        self.assertTrue(audit_probe_retention.is_evidence_path(
            "docs/research/hbk-stepanov-extraction.md"))

    def test_sibling_prefixes_do_not_match(self):
        self.assertFalse(audit_probe_retention.is_evidence_path(
            "docs/research/hbk-stepanov-extraction.md.bak"))
        self.assertFalse(audit_probe_retention.is_evidence_path("scripts/probes-evil/x.py"))


if __name__ == "__main__":
    unittest.main()
