"""Validation of build-timing attribution metadata."""

import copy
from pathlib import Path
import sys
import unittest

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))

from build_timing_metadata import MetadataError, validate_metadata


def valid_metadata():
    return {
        "schema_version": 1,
        "run": {"id": 1, "attempt": 1, "event": "push"},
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


class ValidateMetadataTest(unittest.TestCase):
    def test_valid_metadata_passes(self):
        metadata = valid_metadata()
        self.assertIs(validate_metadata(metadata), metadata)

    def test_non_string_sha_raises_metadata_error(self):
        for field in ("head_sha", "checkout_sha", "base_sha"):
            for bad_value in (123, True, ["a" * 40], {"sha": "a" * 40}):
                metadata = copy.deepcopy(valid_metadata())
                metadata["git"][field] = bad_value
                with self.subTest(field=field, bad_value=bad_value):
                    with self.assertRaises(MetadataError):
                        validate_metadata(metadata)


if __name__ == "__main__":
    unittest.main()
