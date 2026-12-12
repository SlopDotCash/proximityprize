"""A non-UTF-8 timing artifact is malformed metadata, not a crash.

`load_metadata` converted `OSError` and JSON syntax errors to
`MetadataError` — which `build_timing_report.sh` catches to print its
attribution note — but a raw `UnicodeDecodeError` from `read_text`
escaped that handler and crashed the report.
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import build_timing_metadata


class NonUtf8MetadataTests(unittest.TestCase):
    def test_non_utf8_artifact_raises_metadata_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "metadata.json"
            path.write_bytes(b'{"schema_version": 1, "run": "\xff"}')
            with self.assertRaises(build_timing_metadata.MetadataError):
                build_timing_metadata.load_metadata(path)


if __name__ == "__main__":
    unittest.main()
