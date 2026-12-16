#!/usr/bin/env python3
"""Build-timing metadata must not carry keys outside the version-1 schema.

`validate_metadata` checked the keys it knew and ignored the rest, so a
misspelled field (``cache.exact_hitt`` next to a null ``exact_hit``)
validated as a recorded cache result of "unknown" while the real value
sat under a name no reader looks at. The schema version gates format
changes; an unknown key in a version-1 document is malformed.
"""

import copy
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from build_timing_metadata import MetadataError, validate_metadata  # noqa: E402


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


class UnknownKeyTests(unittest.TestCase):
    def test_valid_metadata_still_passes(self):
        self.assertEqual(validate_metadata(copy.deepcopy(VALID)), VALID)

    def test_unknown_top_level_key_is_rejected(self):
        metadata = copy.deepcopy(VALID)
        metadata["cache_result"] = True
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_unknown_section_keys_are_rejected(self):
        for section in ("run", "git", "dependencies", "cache", "runner"):
            metadata = copy.deepcopy(VALID)
            metadata[section]["surprise"] = 1
            with self.subTest(section=section), \
                    self.assertRaises(MetadataError):
                validate_metadata(metadata)

    def test_misspelled_cache_key_does_not_hide_the_value(self):
        metadata = copy.deepcopy(VALID)
        metadata["cache"]["exact_hit"] = None
        metadata["cache"]["exact_hitt"] = True
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)


if __name__ == "__main__":
    unittest.main()
