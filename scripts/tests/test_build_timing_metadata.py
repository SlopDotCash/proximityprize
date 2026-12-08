#!/usr/bin/env python3
"""Positive-integer validation of build-timing metadata.

`_positive_int` must accept only a genuine positive integer: JSON `1.5`
would otherwise be silently truncated to `1` by `int()`, and JSON `1.0`
is a malformed type even though it compares equal to `1`. Numeric strings
stay accepted: `build_metadata` reads these fields from environment
variables, which are always strings.
"""

import copy
import importlib.util
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location(
    "build_timing_metadata", SCRIPTS / "build_timing_metadata.py"
)
metadata_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata_module)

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


def with_field(section, field, value):
    metadata = copy.deepcopy(VALID)
    metadata[section][field] = value
    return metadata


class PositiveIntValidation(unittest.TestCase):
    def test_valid_metadata_passes(self):
        self.assertEqual(
            metadata_module.validate_metadata(copy.deepcopy(VALID)), VALID)

    def test_float_run_id_is_rejected(self):
        # int(1.5) == 1, so without the check the run would be misattributed.
        for value in (1.5, 1.0):
            with self.subTest(value=value), self.assertRaises(
                    metadata_module.MetadataError):
                metadata_module.validate_metadata(
                    with_field("run", "id", value))

    def test_float_run_attempt_is_rejected(self):
        with self.assertRaises(metadata_module.MetadataError):
            metadata_module.validate_metadata(
                with_field("run", "attempt", 2.9))

    def test_float_runner_cores_is_rejected(self):
        with self.assertRaises(metadata_module.MetadataError):
            metadata_module.validate_metadata(
                with_field("runner", "cores", 3.7))

    def test_bool_is_rejected(self):
        for value in (True, False):
            with self.subTest(value=value), self.assertRaises(
                    metadata_module.MetadataError):
                metadata_module.validate_metadata(
                    with_field("run", "id", value))

    def test_numeric_string_still_accepted(self):
        # Environment variables arrive as strings; "12" is a valid run id.
        self.assertEqual(
            metadata_module._positive_int("12", "run.id"), 12)

    def test_non_positive_is_rejected(self):
        for value in (0, -3, "0", "-1"):
            with self.subTest(value=value), self.assertRaises(
                    metadata_module.MetadataError):
                metadata_module.validate_metadata(
                    with_field("run", "id", value))

    def test_load_metadata_rejects_json_float(self):
        # The path CI actually reads: `1.5` parses to a Python float.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json"
            path.write_text(
                json.dumps(with_field("run", "id", 1.5)), encoding="utf-8")
            with self.assertRaises(metadata_module.MetadataError):
                metadata_module.load_metadata(path)

    def test_load_metadata_accepts_valid_json(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json"
            path.write_text(json.dumps(VALID), encoding="utf-8")
            self.assertEqual(metadata_module.load_metadata(path), VALID)


if __name__ == "__main__":
    unittest.main()
