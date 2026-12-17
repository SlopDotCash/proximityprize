"""Timing metadata integers have no leading-zero spelling.

`_positive_int` accepted any run of ASCII digits, so `"01"` validated as
run id 1 and was silently rewritten to a spelling no writer here
produces -- the same silent rewrite the plain-decimal check exists to
refuse for `1_000`, `+5` and non-ASCII digits. GitHub run ids, attempts
and core counts are written without leading zeros.
"""
import importlib.util
from pathlib import Path
import sys
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"
spec = importlib.util.spec_from_file_location("build_timing_metadata_leading_zero", SCRIPT)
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


class LeadingZeroTests(unittest.TestCase):
    def test_leading_zero_spellings_are_rejected(self):
        for value in ("01", "007", "00", "0"):
            with self.subTest(value=value):
                with self.assertRaises(metadata.MetadataError):
                    metadata.validate_metadata(artifact(value))

    def test_plain_spellings_still_validate(self):
        self.assertEqual(
            metadata.validate_metadata(artifact("1"))["run"]["id"], 1)
        self.assertEqual(
            metadata.validate_metadata(artifact("12345"))["run"]["id"], 12345)
        self.assertEqual(
            metadata.validate_metadata(artifact(12345))["run"]["id"], 12345)


if __name__ == "__main__":
    unittest.main()
