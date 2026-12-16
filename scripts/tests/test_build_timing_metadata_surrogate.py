#!/usr/bin/env python3
"""Surrogate strings in build-timing metadata are malformed artifacts.

A lone surrogate (JSON "\\ud800") survives ``json.loads``/``json.dumps``
but is not UTF-8 text. ``build_timing_report.sh`` prints these fields, so
accepting one in ``validate_metadata`` deferred a ``UnicodeEncodeError``
crash to the report instead of the designed ``MetadataError`` attribution
note for a bad artifact.
"""

import copy
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from build_timing_metadata import MetadataError, load_metadata, validate_metadata  # noqa: E402


VALID = {
    "schema_version": 1,
    "run": {"id": 1, "attempt": 1, "event": "pull_request"},
    "git": {"head_sha": "a" * 40, "checkout_sha": "b" * 40,
            "base_sha": "c" * 40, "ref": "refs/pull/1/merge"},
    "dependencies": {"lake_manifest_sha256": "d" * 64},
    "cache": {"primary_key": "key", "matched_key": None, "exact_hit": True},
    "runner": {"os": "Linux", "arch": "X64", "image_os": "ubuntu-24.04",
               "image_version": "1", "cores": 4},
}


class SurrogateTests(unittest.TestCase):
    def test_surrogate_cache_key_is_rejected(self):
        metadata = copy.deepcopy(VALID)
        metadata["cache"]["primary_key"] = "key\ud800x"
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_surrogate_event_is_rejected(self):
        metadata = copy.deepcopy(VALID)
        metadata["run"]["event"] = "push\udfff"
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_load_metadata_rejects_surrogate_from_json(self):
        metadata = copy.deepcopy(VALID)
        metadata["git"]["ref"] = "refs/heads/\ud800"
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json"
            path.write_text(json.dumps(metadata), encoding="utf-8")
            with self.assertRaises(MetadataError):
                load_metadata(path)

    def test_valid_metadata_still_passes(self):
        self.assertEqual(validate_metadata(copy.deepcopy(VALID)), VALID)


if __name__ == "__main__":
    unittest.main()
