"""Whitespace-only timing metadata strings are not values.

``_string`` only rejected the empty string, so ``" "`` as the event, ref
or runner OS passed validation and rendered as a blank attribution, and
``_optional_string`` kept ``" "`` as a cache key / image name instead of
the null the builder writes for an absent value.
"""
import copy
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from build_timing_metadata import MetadataError, _optional_string, validate_metadata

VALID = {
    "schema_version": 1,
    "run": {"id": 1, "attempt": 1, "event": "pull_request"},
    "git": {"head_sha": "a" * 40, "checkout_sha": "b" * 40,
            "base_sha": "c" * 40, "ref": "refs/pull/1/merge"},
    "dependencies": {"lake_manifest_sha256": "d" * 64},
    "cache": {"primary_key": "key", "matched_key": "key", "exact_hit": True},
    "runner": {"os": "Linux", "arch": "X64", "image_os": "ubuntu-24.04",
               "image_version": "1", "cores": 4},
}


class WhitespaceStringTests(unittest.TestCase):
    def test_whitespace_only_required_fields_rejected(self):
        for section, field in (("run", "event"), ("git", "ref"),
                               ("runner", "os"), ("runner", "arch"),
                               ("cache", "primary_key"),
                               ("runner", "image_os")):
            for value in (" ", "\n", " padded"):
                with self.subTest(section=section, field=field, value=value):
                    metadata = copy.deepcopy(VALID)
                    metadata[section][field] = value
                    with self.assertRaises(MetadataError):
                        validate_metadata(metadata)

    def test_optional_string_blank_is_absent(self):
        self.assertIsNone(_optional_string(None))
        self.assertIsNone(_optional_string(""))
        self.assertIsNone(_optional_string("  \n"))
        self.assertEqual(_optional_string(" key "), "key")

    def test_whitespace_only_sha_normalises_to_none(self):
        metadata = copy.deepcopy(VALID)
        metadata["git"]["head_sha"] = " "
        self.assertIsNone(validate_metadata(metadata)["git"]["head_sha"])

    def test_valid_metadata_still_validates(self):
        self.assertEqual(validate_metadata(copy.deepcopy(VALID)), VALID)


if __name__ == "__main__":
    unittest.main()
