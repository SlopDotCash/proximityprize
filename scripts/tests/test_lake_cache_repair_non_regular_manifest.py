"""A non-regular lake-manifest must fail repair-lake-cache closed.

repair() returned [] whenever lake-manifest.json was not a regular
file, so a directory, FIFO, or dangling symlink at that path -- a
broken checkout, not an absent manifest -- was reported as a clean
repair and left in place for Lake to fail on. Only a genuinely missing
manifest means there is no cache to repair.
"""
import importlib.util
import json
import os
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "cache_repair", Path(__file__).parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class NonRegularManifestTest(unittest.TestCase):
    def test_directory_manifest_raises_value_error(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").mkdir()
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                repair.repair(root)

    def test_dangling_symlink_manifest_raises_value_error(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            os.symlink(root / "missing.json", root / "lake-manifest.json")
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                repair.repair(root)

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires os.mkfifo")
    def test_fifo_manifest_raises_value_error(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            os.mkfifo(root / "lake-manifest.json")
            with self.assertRaisesRegex(ValueError, "not a regular file"):
                repair.repair(root)

    def test_missing_manifest_still_repairs_nothing(self):
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(repair.repair(Path(directory)), [])

    def test_regular_manifest_still_repairs_nothing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(
                json.dumps({"packages": []}), encoding="utf-8")
            self.assertEqual(repair.repair(root), [])


if __name__ == "__main__":
    unittest.main()
