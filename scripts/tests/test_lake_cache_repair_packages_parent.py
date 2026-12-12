"""A non-directory above the packages path must not read as clean.

Follow-up to the packages-path check: if a restored cache leaves
``.lake`` itself as a regular file or a dangling symlink, both
``exists()`` and ``is_symlink()`` on ``.lake/packages`` are False, so
``repair`` returned ``[]`` and reported a clean cache while Lake went
on to fail on the broken ``.lake`` path.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "cache_repair", Path(__file__).resolve().parents[1] / "repair-lake-cache.py"
)
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class CacheRepairPackagesParent(unittest.TestCase):
    def make_root(self, directory, packages_dir=None):
        root = Path(directory)
        manifest = {"packages": [{"type": "git", "name": "bad"}]}
        if packages_dir is not None:
            manifest["packagesDir"] = packages_dir
        (root / "lake-manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
        return root

    def test_lake_path_regular_file_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            (root / ".lake").write_text("not a directory", encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertEqual((root / ".lake").read_text(encoding="utf-8"), "not a directory")

    def test_lake_path_dangling_symlink_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            (root / ".lake").symlink_to(root / "gone")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertTrue((root / ".lake").is_symlink())

    def test_nested_packages_dir_blocked_component_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory, packages_dir="a/b/packages")
            (root / "a").mkdir()
            (root / "a/b").write_text("not a directory", encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)

    def test_missing_lake_dir_still_returns_empty(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            self.assertEqual(repair.repair(root), [])


if __name__ == "__main__":
    unittest.main()
