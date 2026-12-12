"""Malformed timing metadata must fail as MetadataError, not crash.

The build-timing report catches ``MetadataError`` to print its
attribution note for a bad artifact. Deeply nested JSON makes the
decoder raise ``RecursionError`` rather than ``JSONDecodeError``, so a
malformed artifact crashed the report with a traceback instead.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "build_timing_metadata",
    Path(__file__).resolve().parents[1] / "build_timing_metadata.py",
)
metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(metadata)


class BuildTimingMetadataNestedJsonTests(unittest.TestCase):
    def test_deeply_nested_json_is_a_metadata_error(self):
        with tempfile.TemporaryDirectory() as directory:
            artifact = Path(directory) / "metadata.json"
            artifact.write_text("[" * 10000 + "]" * 10000, encoding="utf-8")
            with self.assertRaises(metadata.MetadataError):
                metadata.load_metadata(artifact)

    def test_oversized_integer_json_is_a_metadata_error(self):
        with tempfile.TemporaryDirectory() as directory:
            artifact = Path(directory) / "metadata.json"
            artifact.write_text(
                '{"value": ' + "9" * 5000 + "}", encoding="utf-8"
            )
            with self.assertRaises(metadata.MetadataError):
                metadata.load_metadata(artifact)


if __name__ == "__main__":
    unittest.main()
