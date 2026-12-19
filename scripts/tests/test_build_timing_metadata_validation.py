#!/usr/bin/env python3
"""Validation of build-timing metadata values and required keys.

`validate_metadata` must reject metadata the timing report cannot consume:

* a float where a positive integer belongs (`run.id`, `run.attempt`,
  `runner.cores`): `int(1.5)` silently truncates to 1, so the recorded
  value is not the value that was written;
* a document missing a key the report dereferences (`git.head_sha`,
  `git.checkout_sha`, `git.base_sha`, `cache.primary_key`,
  `cache.matched_key`, `cache.exact_hit`, `runner.image_os`,
  `runner.image_version`, `runner.cores`): `load_metadata` accepts it,
  then `build_timing_report.sh render` dies with `KeyError` instead of
  printing the designed attribution note for a bad artifact.

A key may still be present with a null value where the builder writes null
for an absent value; only a missing key is rejected.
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
    "cache": {"primary_key": "key", "matched_key": "key", "exact_hit": True},
    "runner": {"os": "Linux", "arch": "X64", "image_os": "ubuntu-24.04",
               "image_version": "1", "cores": 4},
}


def without(*path):
    metadata = copy.deepcopy(VALID)
    target = metadata
    for key in path[:-1]:
        target = target[key]
    del target[path[-1]]
    return metadata


class PositiveIntTests(unittest.TestCase):
    def test_float_run_id_is_rejected(self):
        metadata = copy.deepcopy(VALID)
        metadata["run"]["id"] = 1.5
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_float_run_attempt_is_rejected(self):
        metadata = copy.deepcopy(VALID)
        metadata["run"]["attempt"] = 2.0
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_float_runner_cores_is_rejected(self):
        metadata = copy.deepcopy(VALID)
        metadata["runner"]["cores"] = 4.5
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_int_and_digit_string_values_still_accepted(self):
        # The builder parses environment strings, so a digit string keeps
        # meaning the same value; only a float truncates silently.
        metadata = copy.deepcopy(VALID)
        metadata["run"]["id"] = 7
        metadata["run"]["attempt"] = 2
        metadata["runner"]["cores"] = 4
        self.assertEqual(validate_metadata(metadata), metadata)

    def test_load_metadata_rejects_float_id_from_json(self):
        metadata = copy.deepcopy(VALID)
        metadata["run"]["id"] = 1.5
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json"
            path.write_text(json.dumps(metadata), encoding="utf-8")
            with self.assertRaises(MetadataError):
                load_metadata(path)


class RequiredKeyTests(unittest.TestCase):
    def test_valid_metadata_passes(self):
        self.assertEqual(validate_metadata(copy.deepcopy(VALID)), VALID)

    def test_null_optional_values_still_pass(self):
        metadata = copy.deepcopy(VALID)
        metadata["cache"]["exact_hit"] = None
        metadata["cache"]["matched_key"] = None
        metadata["runner"]["image_os"] = None
        metadata["runner"]["image_version"] = None
        metadata["runner"]["cores"] = None
        self.assertEqual(validate_metadata(metadata), metadata)

    def test_missing_git_sha_keys_are_rejected(self):
        for field in ("head_sha", "checkout_sha", "base_sha"):
            with self.subTest(field=field), self.assertRaises(MetadataError):
                validate_metadata(without("git", field))

    def test_missing_cache_keys_are_rejected(self):
        for field in ("primary_key", "matched_key", "exact_hit"):
            with self.subTest(field=field), self.assertRaises(MetadataError):
                validate_metadata(without("cache", field))

    def test_missing_runner_keys_are_rejected(self):
        for field in ("image_os", "image_version", "cores"):
            with self.subTest(field=field), self.assertRaises(MetadataError):
                validate_metadata(without("runner", field))


if __name__ == "__main__":
    unittest.main()
