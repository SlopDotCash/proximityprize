"""Timing metadata is JSON; a non-JSON output is refused."""
import importlib.util
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPT = Path(__file__).resolve().parents[1] / "build_timing_metadata.py"
spec = importlib.util.spec_from_file_location("build_timing_metadata", SCRIPT)
build_timing_metadata = importlib.util.module_from_spec(spec)
spec.loader.exec_module(build_timing_metadata)


class TimingNonJsonOutputTests(unittest.TestCase):
    def write(self, root, output):
        manifest = root / "lake-manifest.json"
        manifest.write_text("{}", encoding="utf-8")
        with mock.patch.object(build_timing_metadata, "build_metadata",
                               return_value={"schema_version": 1}), \
                mock.patch.dict(os.environ,
                                {"BUILD_TIMING_MANIFEST": str(manifest)}):
            build_timing_metadata.write_metadata(output)

    def test_non_json_output_is_refused_and_kept(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("notes.md", "data.txt", "metadata",
                         "metadata.json.gz", "Foo.lean"):
                output = root / name
                output.write_text("keep me\n", encoding="utf-8")
                with self.assertRaises(
                        build_timing_metadata.MetadataError, msg=name):
                    self.write(root, output)
                self.assertEqual(output.read_text(encoding="utf-8"),
                                 "keep me\n", name)

    def test_json_output_still_writes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("metadata.json", "metadata.JSON"):
                output = root / name
                self.write(root, output)
                self.assertIn("schema_version",
                              output.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
