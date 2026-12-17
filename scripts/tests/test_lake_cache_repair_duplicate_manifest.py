"""Duplicate keys in lake-manifest.json must fail repair-lake-cache closed.

Plain ``json.loads`` keeps the last duplicate silently, so a manifest
spelling "packages" twice repaired only the second list and reported a
clean cache while the first list's broken packages stayed in place; a
duplicated "packagesDir" likewise redirected the quarantine to the
second tree.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "cache_repair_duplicate",
    Path(__file__).parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class DuplicateManifestTest(unittest.TestCase):
    def repair_with(self, manifest_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(
                manifest_text, encoding="utf-8")
            return repair.repair(root)

    def test_duplicate_keys_raise_value_error(self):
        for text in (
            '{"packages": [{"type": "git", "name": "broken"}],'
            ' "packages": []}',
            '{"packages": [], "packagesDir": ".lake/packages",'
            ' "packagesDir": "elsewhere"}',
            '{"packages": [{"type": "git", "name": "broken",'
            ' "name": "other"}]}',
        ):
            with self.subTest(text=text):
                with self.assertRaisesRegex(ValueError, "duplicate key"):
                    self.repair_with(text)

    def test_duplicate_packages_quarantines_nothing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cached = root / ".lake/packages/broken"
            cached.mkdir(parents=True)
            (root / "lake-manifest.json").write_text(
                '{"packages": [{"type": "git", "name": "broken"}],'
                ' "packages": []}', encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "duplicate key"):
                repair.repair(root)
            self.assertTrue(cached.is_dir())

    def test_well_formed_manifest_still_repairs_nothing(self):
        self.assertEqual(
            self.repair_with(json.dumps({"packages": []})), [])


if __name__ == "__main__":
    unittest.main()
