"""A malformed lake-manifest must fail repair-lake-cache closed, cleanly.

repair() raised ValueError for an invalid packagesDir/package name, but
a manifest of the wrong shape -- not an object, no "packages" list, a
non-object package entry, invalid JSON syntax -- crashed with
AttributeError/KeyError/TypeError/JSONDecodeError tracebacks instead of
the same fail-closed ValueError, so CI logs showed a crash in the
repair tool rather than the broken cache it exists to quarantine.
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


class MalformedManifestTest(unittest.TestCase):
    def repair_with(self, manifest_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "lake-manifest.json").write_text(manifest_text, encoding="utf-8")
            return repair.repair(root)

    def test_wrong_shape_manifests_raise_value_error(self):
        for text in (
            "[]",
            "{}",
            '{"packages": {}}',
            '{"packages": ["mathlib"]}',
            '{"packages": [{"name": "mathlib"}]}',
            '{"packages": [{"type": null, "name": "mathlib"}]}',
            '{"packages": [{"type": "git", "name": 42}]}',
            "not json",
        ):
            with self.subTest(text=text):
                with self.assertRaises(ValueError):
                    self.repair_with(text)

    def test_later_invalid_name_prevents_any_quarantine(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            cached = root / ".lake/packages/broken"
            cached.mkdir(parents=True)
            (root / "lake-manifest.json").write_text(json.dumps({"packages": [
                {"type": "git", "name": "broken"},
                {"type": "git", "name": "../outside"},
            ]}), encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertTrue(cached.is_dir())

    def test_well_formed_manifest_still_repairs_nothing(self):
        self.assertEqual(
            self.repair_with(json.dumps({"packages": []})), [])


if __name__ == "__main__":
    unittest.main()
