"""Timing metadata integers must be written as plain decimal digits.

`_positive_int` fed strings straight to `int()`, which also accepts
underscore separators (`1_000`), a leading `+`, surrounding whitespace,
and non-ASCII decimal digits. A metadata artifact (or env value) written
that way validated and was silently rewritten to a different spelling of
the run id / attempt / core count than the one recorded.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"
spec = importlib.util.spec_from_file_location("build_timing_metadata_int", SCRIPT)
metadata = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = metadata
spec.loader.exec_module(metadata)


def artifact(run_id):
    return {
        "schema_version": 1,
        "run": {"id": run_id, "attempt": 1, "event": "push"},
        "git": {"head_sha": None, "checkout_sha": None, "base_sha": None,
                "ref": "refs/heads/main"},
        "dependencies": {"lake_manifest_sha256": "0" * 64},
        "cache": {"primary_key": None, "matched_key": None, "exact_hit": None},
        "runner": {"os": "Linux", "arch": "X64", "image_os": None,
                   "image_version": None, "cores": 4},
    }


class IntSpellingTests(unittest.TestCase):
    def test_non_decimal_spellings_are_rejected(self):
        for value in ("1_000", "+5", " 5", "5 ", "١٢", "0x10", "5.0"):
            with self.subTest(value=value):
                with self.assertRaises(metadata.MetadataError):
                    metadata.validate_metadata(artifact(value))

    def test_plain_decimal_and_int_still_validate(self):
        self.assertEqual(
            metadata.validate_metadata(artifact("12345"))["run"]["id"], 12345)
        self.assertEqual(
            metadata.validate_metadata(artifact(12345))["run"]["id"], 12345)


if __name__ == "__main__":
    unittest.main()
