"""A lake-manifest with duplicate JSON keys must fail repair closed.

json.loads keeps only the last spelling of a repeated key, so a
manifest carrying "packages" twice -- the git packages first, an empty
list second -- silently dropped every package repair-lake-cache was
meant to check and reported a clean repair while the broken cached
package stayed in place for Lake to fail on.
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


class DuplicateKeysManifestTest(unittest.TestCase):
    def repair_with(self, manifest_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(manifest_text, encoding="utf-8")
            return repair.repair(root)

    def test_duplicate_keys_raise_value_error(self):
        for text in (
            '{"packages": [{"type": "git", "name": "broken"}], "packages": []}',
            '{"packages": [], "packages": [{"type": "git", "name": "broken"}]}',
            '{"packages": [{"type": "git", "name": "broken", "name": "other"}]}',
            '{"packagesDir": ".lake/packages", "packagesDir": "elsewhere",'
            ' "packages": []}',
        ):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    self.repair_with(text)

    def test_duplicate_packages_key_quarantines_nothing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cached = root / ".lake/packages/broken"
            cached.mkdir(parents=True)
            (root / "lake-manifest.json").write_text(
                '{"packages": [{"type": "git", "name": "broken"}],'
                ' "packages": []}', encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertTrue(cached.is_dir())

    def test_well_formed_manifest_still_repairs_nothing(self):
        self.assertEqual(
            self.repair_with(json.dumps({"packages": []})), [])


if __name__ == "__main__":
    unittest.main()
