"""A lake-manifest with duplicate keys is malformed, not last-wins."""
import importlib.util
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "repair-lake-cache.py"
spec = importlib.util.spec_from_file_location("repair_lake_cache", SCRIPT)
repair_lake_cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair_lake_cache)


class DuplicateManifestKeysTests(unittest.TestCase):
    def repair_with(self, content):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        (root / "lake-manifest.json").write_text(content, encoding="utf-8")
        return repair_lake_cache.repair(root)

    def test_duplicate_keys_are_refused(self):
        for content in (
                '{"packages": [], "packagesDir": "elsewhere",'
                ' "packagesDir": ".lake/packages"}',
                '{"packages": [{"type": "git", "type": "path",'
                ' "name": "Foo"}]}'):
            with self.assertRaises(ValueError) as caught:
                self.repair_with(content)
            self.assertIn("duplicate", str(caught.exception))

    def test_valid_manifest_still_repairs(self):
        self.assertEqual(self.repair_with('{"packages": []}'), [])


if __name__ == "__main__":
    unittest.main()
