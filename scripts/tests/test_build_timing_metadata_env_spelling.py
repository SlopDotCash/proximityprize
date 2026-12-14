"""Blank or padded build-timing environment values keep their meaning.

A whitespace-only ``BUILD_TIMING_CHECKOUT_SHA`` was truthy, so it replaced
the git fallback and then normalised to a null checkout SHA, losing the
attribution. The same spelling of ``BUILD_TIMING_CACHE_EXACT_HIT`` raised
instead of reading as absent, and a padded ``" true "`` raised too, while
the other optional environment values strip surrounding whitespace.
"""
import os
import sys
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_timing_metadata
from build_timing_metadata import MetadataError, _checkout_sha, _parse_optional_bool


class EnvSpellingTests(unittest.TestCase):
    def test_blank_checkout_sha_falls_back_to_git(self):
        completed = mock.Mock(stdout="a" * 40 + "\n")
        with mock.patch.dict(os.environ, {"BUILD_TIMING_CHECKOUT_SHA": "  "}):
            with mock.patch.object(
                    build_timing_metadata.subprocess, "run",
                    return_value=completed) as run:
                self.assertEqual(_checkout_sha(), "a" * 40)
        run.assert_called_once()

    def test_padded_checkout_sha_is_used_stripped(self):
        with mock.patch.dict(
                os.environ, {"BUILD_TIMING_CHECKOUT_SHA": " " + "b" * 40 + " "}):
            with mock.patch.object(
                    build_timing_metadata.subprocess, "run") as run:
                self.assertEqual(_checkout_sha(), "b" * 40)
        run.assert_not_called()

    def test_blank_and_padded_exact_hit(self):
        self.assertIsNone(_parse_optional_bool(None))
        self.assertIsNone(_parse_optional_bool(""))
        self.assertIsNone(_parse_optional_bool("  \n"))
        self.assertIs(_parse_optional_bool(" true "), True)
        self.assertIs(_parse_optional_bool("False"), False)
        with self.assertRaises(MetadataError):
            _parse_optional_bool(" yes ")


if __name__ == "__main__":
    unittest.main()
