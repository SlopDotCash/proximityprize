"""An empty-string SHA must validate to the null the builder writes.

``_optional_sha("")`` returns None (the builder's spelling of an absent
SHA), but ``validate_metadata`` discarded the return value, so an
artifact carrying ``""`` passed validation still carrying ``""`` --
a value no writer produces and consumers must special-case.
"""
import copy
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from build_timing_metadata import validate_metadata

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


class EmptyShaTests(unittest.TestCase):
    def test_empty_sha_normalises_to_none(self):
        for field in ("head_sha", "checkout_sha", "base_sha"):
            with self.subTest(field=field):
                metadata = copy.deepcopy(VALID)
                metadata["git"][field] = ""
                validated = validate_metadata(metadata)
                self.assertIsNone(validated["git"][field])


if __name__ == "__main__":
    unittest.main()
