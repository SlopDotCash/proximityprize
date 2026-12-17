"""A lake-manifest with a duplicate key must fail repair-lake-cache closed.

``json.loads`` keeps the last value of a repeated key, so a manifest
spelled ``{"packages": [{"type": "git", "name": "broken"}],
"packages": []}`` dropped the broken package from the repair list:
repair reported a clean cache while the broken package stayed in
place for Lake to fail on. An escaped spelling of the same key and a
repeated "type"/"name" inside a package entry are the same ambiguity.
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


class DuplicateKeyManifestTest(unittest.TestCase):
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
            '{"packages": [], "pack\\u0061ges":'
            ' [{"type": "git", "name": "broken"}]}',
            '{"packagesDir": ".lake/packages",'
            ' "packagesDir": "elsewhere", "packages": []}',
            '{"packages": [{"type": "git", "type": "path",'
            ' "name": "broken"}]}',
        ):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    self.repair_with(text)

    def test_well_formed_manifest_still_repairs_nothing(self):
        self.assertEqual(
            self.repair_with(json.dumps({"packages": []})), [])


if __name__ == "__main__":
    unittest.main()
