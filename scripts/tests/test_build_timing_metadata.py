"""Schema-version validation of build-timing metadata."""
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
    "build_timing_metadata", SCRIPTS / "build_timing_metadata.py")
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
