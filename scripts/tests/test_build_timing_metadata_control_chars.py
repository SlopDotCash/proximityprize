#!/usr/bin/env python3
"""Embedded control characters in timing metadata strings are refused.

``_string`` only rejected empty/whitespace-padded values, so
``"push\\ninjected"`` as the event or an escape sequence in the runner
OS passed validation; the report blanks CR/LF but carries the other
control characters into the bot comment verbatim. ``_optional_string``
likewise kept an embedded NUL/newline in a cache key or image name.
No writer produces a control character in any of these fields.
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
    "cache": {"primary_key": "key", "matched_key": None, "exact_hit": True},
    "runner": {"os": "Linux", "arch": "X64", "image_os": "ubuntu-24.04",
               "image_version": "1", "cores": 4},
}


class ControlCharacterTests(unittest.TestCase):
    def test_embedded_control_characters_rejected(self):
        for section, field in (("run", "event"), ("git", "ref"),
                               ("runner", "os"), ("runner", "arch"),
                               ("cache", "primary_key"),
                               ("runner", "image_os")):
            for value in ("a\nb", "a\rb", "a\tb", "a\x00b", "a\x1b[31mb"):
                with self.subTest(section=section, field=field, value=value):
                    metadata = copy.deepcopy(VALID)
                    metadata[section][field] = value
                    with self.assertRaises(MetadataError):
                        validate_metadata(metadata)

    def test_optional_string_embedded_control_rejected(self):
        for value in ("key\nx", "key\x00x", "key\x1bx"):
            with self.subTest(value=value), self.assertRaises(MetadataError):
                _optional_string(value)

    def test_blank_and_padded_optional_strings_unchanged(self):
        self.assertIsNone(_optional_string(None))
        self.assertIsNone(_optional_string("  \n"))
        self.assertEqual(_optional_string(" key "), "key")

    def test_valid_metadata_still_validates(self):
        self.assertEqual(validate_metadata(copy.deepcopy(VALID)), VALID)


if __name__ == "__main__":
    unittest.main()
