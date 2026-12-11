"""Timing metadata validation must not let non-integer numbers pass as integers.

Also covers validation of build-timing attribution metadata (SHA fields and
schema version).
"""
import copy
import importlib.util
import json
import tempfile
from pathlib import Path
import unittest

spec = importlib.util.spec_from_file_location(
    "build_timing_metadata", Path(__file__).parents[1] / "build_timing_metadata.py")
metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata)

MetadataError = metadata.MetadataError
validate_metadata = metadata.validate_metadata
metadata_module = metadata


def valid_metadata():
    return {
        "schema_version": 1,
        "run": {"id": 123, "attempt": 1, "event": "push"},
        "git": {"head_sha": None, "checkout_sha": "a" * 40, "base_sha": None,
                "ref": "refs/heads/main"},
        "dependencies": {"lake_manifest_sha256": "b" * 64},
        "cache": {"primary_key": None, "matched_key": None, "exact_hit": None},
        "runner": {"os": "Linux", "arch": "X64", "image_os": None,
                   "image_version": None, "cores": 4},
    }


def valid_metadata_with_head_sha():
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


class BuildTimingMetadataTests(unittest.TestCase):
    def test_valid_metadata_passes(self):
        self.assertEqual(valid_metadata(), metadata.validate_metadata(valid_metadata()))

    def test_fractional_run_id_is_rejected(self):
        value = valid_metadata()
        value["run"]["id"] = 1.9
        with self.assertRaises(metadata.MetadataError):
            metadata.validate_metadata(value)

    def test_float_cores_are_rejected(self):
        value = valid_metadata()
        value["runner"]["cores"] = 2.5
        with self.assertRaises(metadata.MetadataError):
            metadata.validate_metadata(value)

    def test_boolean_schema_version_is_rejected(self):
        value = valid_metadata()
        value["schema_version"] = True
        with self.assertRaises(metadata.MetadataError):
            metadata.validate_metadata(value)

    def test_string_run_id_is_normalized_to_int(self):
        value = valid_metadata()
        value["run"]["id"] = "123"
        validated = metadata.validate_metadata(copy.deepcopy(value))
        self.assertEqual(123, validated["run"]["id"])
        self.assertIsInstance(validated["run"]["id"], int)


class ValidateMetadataTest(unittest.TestCase):
    def test_valid_metadata_passes(self):
        metadata = valid_metadata_with_head_sha()
        self.assertIs(validate_metadata(metadata), metadata)

    def test_non_string_sha_raises_metadata_error(self):
        for field in ("head_sha", "checkout_sha", "base_sha"):
            for bad_value in (123, True, ["a" * 40], {"sha": "a" * 40}):
                metadata = copy.deepcopy(valid_metadata_with_head_sha())
                metadata["git"][field] = bad_value
                with self.subTest(field=field, bad_value=bad_value):
                    with self.assertRaises(MetadataError):
                        validate_metadata(metadata)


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


def with_schema_version(value):
    metadata = copy.deepcopy(VALID)
    if value is None:
        del metadata["schema_version"]
    else:
        metadata["schema_version"] = value
    return metadata


class SchemaVersion(unittest.TestCase):
    def test_valid_metadata_passes(self):
        self.assertEqual(
            metadata_module.validate_metadata(copy.deepcopy(VALID)), VALID)

    def test_bool_schema_version_is_rejected(self):
        # True == 1 in Python, so a plain equality check accepts it.
        for value in (True, False):
            with self.subTest(value=value), self.assertRaises(
                    metadata_module.MetadataError):
                metadata_module.validate_metadata(with_schema_version(value))

    def test_float_schema_version_is_rejected(self):
        # 1.0 == 1 in Python, so a plain equality check accepts it.
        with self.assertRaises(metadata_module.MetadataError):
            metadata_module.validate_metadata(with_schema_version(1.0))

    def test_string_schema_version_is_rejected(self):
        with self.assertRaises(metadata_module.MetadataError):
            metadata_module.validate_metadata(with_schema_version("1"))

    def test_wrong_schema_version_is_rejected(self):
        with self.assertRaises(metadata_module.MetadataError):
            metadata_module.validate_metadata(with_schema_version(2))

    def test_missing_schema_version_is_rejected(self):
        with self.assertRaises(metadata_module.MetadataError):
            metadata_module.validate_metadata(with_schema_version(None))

    def test_load_metadata_rejects_json_true(self):
        # The JSON path is what CI actually reads: `true` parses to True.
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json"
            path.write_text(json.dumps(with_schema_version(True)), encoding="utf-8")
            with self.assertRaises(metadata_module.MetadataError):
                metadata_module.load_metadata(path)

    def test_load_metadata_accepts_valid_json(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "metadata.json"
            path.write_text(json.dumps(VALID), encoding="utf-8")
            self.assertEqual(metadata_module.load_metadata(path), VALID)


if __name__ == "__main__":
    unittest.main()
