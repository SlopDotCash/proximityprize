"""A deeply nested lake-manifest must fail repair-lake-cache closed, cleanly.

repair() already turned a malformed manifest (wrong shape, invalid JSON
syntax, non-UTF-8 bytes) into the fail-closed ValueError main() reports,
but a deeply nested JSON document raises RecursionError from the decoder,
which escaped as a traceback instead of the same clean error -- the same
gap build_timing_metadata.load_metadata already closes.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "cache_repair", Path(__file__).parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class NestedManifestTest(unittest.TestCase):
    def repair_with(self, manifest_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(
                manifest_text, encoding="utf-8")
            return repair.repair(root)

    def test_deeply_nested_manifest_raises_value_error(self):
        nested = "[" * 10000 + "]" * 10000
        with self.assertRaises(ValueError):
            self.repair_with(nested)

    def test_well_formed_manifest_still_repairs_nothing(self):
        self.assertEqual(
            self.repair_with(json.dumps({"packages": []})), [])


if __name__ == "__main__":
    unittest.main()
