#!/usr/bin/env python3
"""`cache.exact_hit` must agree with the primary and matched cache keys.

The timing report trusts `exact_hit` first (and a matched key over a
false `exact_hit`), so metadata whose flag contradicts both keys
rendered a fallback restore as an "exact hit" (or the reverse) instead
of taking the malformed-artifact attribution note. A true flag asserts a
match, so it needs a matched key equal to the primary key.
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
    "cache": {"primary_key": "key", "matched_key": "key", "exact_hit": True},
    "runner": {"os": "Linux", "arch": "X64", "image_os": "ubuntu-24.04",
               "image_version": "1", "cores": 4},
}


def with_cache(primary, matched, exact):
    metadata = copy.deepcopy(VALID)
    metadata["cache"] = {"primary_key": primary, "matched_key": matched,
                         "exact_hit": exact}
    return metadata


class ExactHitConsistencyTests(unittest.TestCase):
    def test_exact_hit_on_a_fallback_key_is_rejected(self):
        with self.assertRaises(MetadataError):
            validate_metadata(with_cache("key", "fallback", True))

    def test_no_exact_hit_on_the_primary_key_is_rejected(self):
        with self.assertRaises(MetadataError):
            validate_metadata(with_cache("key", "key", False))

    def test_exact_hit_without_a_match_is_rejected(self):
        for primary, matched in (("key", None), (None, None), (None, "fallback")):
            with self.subTest(primary=primary, matched=matched):
                with self.assertRaises(MetadataError):
                    validate_metadata(with_cache(primary, matched, True))

    def test_missing_exact_hit_is_a_metadata_error(self):
        metadata = with_cache("key", "key", True)
        del metadata["cache"]["exact_hit"]
        with self.assertRaises(MetadataError):
            validate_metadata(metadata)

    def test_consistent_cache_states_still_pass(self):
        for primary, matched, exact in (
            ("key", "key", True),
            ("key", "fallback", False),
            ("key", None, False),
            ("key", "key", None),
            (None, "fallback", False),
            (None, "fallback", None),
            (None, None, None),
            ("key", "fallback", None),
        ):
            with self.subTest(primary=primary, matched=matched, exact=exact):
                metadata = with_cache(primary, matched, exact)
                self.assertEqual(validate_metadata(metadata), metadata)


if __name__ == "__main__":
    unittest.main()
