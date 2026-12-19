"""Duplicate keys in timing metadata must fail as MetadataError.

Plain ``json.loads`` keeps the last duplicate silently, so an artifact
carrying two ``schema_version`` (or nested ``git.head_sha``) values
validated -- and was attributed by the build-timing report -- as
whichever happened to come last. The writer never emits duplicates;
``scripts/kb/check_generated.py`` and the downstream-import remap
already reject them instead of keeping the last.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "build_timing_metadata",
    Path(__file__).resolve().parents[1] / "build_timing_metadata.py",
)
metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata)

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


class BuildTimingMetadataDuplicateKeysTests(unittest.TestCase):
    def load_text(self, text):
        with tempfile.TemporaryDirectory() as directory:
            artifact = Path(directory) / "metadata.json"
            artifact.write_text(text, encoding="utf-8")
            return metadata.load_metadata(artifact)

    def test_valid_metadata_still_loads(self):
        self.assertEqual(self.load_text(json.dumps(VALID)), VALID)

    def test_duplicate_top_level_key_is_a_metadata_error(self):
        # The last duplicate wins under plain json.loads, so this
        # artifact validated as schema 1 despite also claiming 999.
        text = '{"schema_version": 999, ' + json.dumps(VALID)[1:]
        with self.assertRaises(metadata.MetadataError):
            self.load_text(text)

    def test_duplicate_nested_key_is_a_metadata_error(self):
        text = json.dumps(VALID).replace(
            '"head_sha": "' + "a" * 40 + '"',
            '"head_sha": "' + "e" * 40 + '", "head_sha": "' + "a" * 40 + '"',
            1)
        with self.assertRaises(metadata.MetadataError):
            self.load_text(text)


if __name__ == "__main__":
    unittest.main()
