#!/usr/bin/env python3
"""Tests for build-timing attribution metadata validation."""
import copy
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))
import build_timing_metadata as metadata


def valid_metadata():
    return {
        "schema_version": 1,
        "run": {"id": 123, "attempt": 1, "event": "push"},
        "git": {
            "head_sha": "a" * 40,
            "checkout_sha": "b" * 40,
            "base_sha": None,
            "ref": "refs/heads/main",
        },
        "dependencies": {"lake_manifest_sha256": "c" * 64},
        "cache": {"primary_key": None, "matched_key": None, "exact_hit": None},
        "runner": {
            "os": "Linux",
            "arch": "X64",
            "image_os": None,
            "image_version": None,
            "cores": 4,
        },
    }


class BuildTimingMetadataTests(unittest.TestCase):
    def test_valid_metadata_passes(self):
        self.assertEqual(metadata.validate_metadata(valid_metadata())["run"]["id"], 123)

    def test_fractional_run_id_is_rejected_not_truncated(self):
        payload = valid_metadata()
        payload["run"]["id"] = 123.9
        with self.assertRaises(metadata.MetadataError):
            metadata.validate_metadata(payload)

    def test_infinite_cores_is_a_metadata_error_not_a_crash(self):
        payload = valid_metadata()
        payload["runner"]["cores"] = float("inf")
        with self.assertRaises(metadata.MetadataError):
            metadata.validate_metadata(payload)

    def test_boolean_schema_version_is_rejected(self):
        payload = copy.deepcopy(valid_metadata())
        payload["schema_version"] = True
        with self.assertRaises(metadata.MetadataError):
            metadata.validate_metadata(payload)


if __name__ == "__main__":
    unittest.main()
