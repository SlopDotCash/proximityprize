"""A non-directory at the packages path must not read as a clean cache.

A restored CI cache can leave a regular file or a dangling symlink where
``.lake/packages`` should be. ``repair`` used to return ``[]`` for any
non-directory, exactly as for a missing (unpopulated) cache, so the
broken path stayed in place and Lake failed on it later.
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


class CacheRepairPackagesPath(unittest.TestCase):
    def make_root(self, directory: str) -> Path:
        root = Path(directory)
        (root / "lake-manifest.json").write_text(
            json.dumps({"packages": [{"type": "git", "name": "bad"}]}),
            encoding="utf-8",
        )
        (root / ".lake").mkdir()
        return root

    def test_packages_path_regular_file_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            (root / ".lake/packages").write_text("not a directory", encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertEqual(
                (root / ".lake/packages").read_text(encoding="utf-8"),
                "not a directory",
            )

    def test_packages_path_dangling_symlink_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            (root / ".lake/packages").symlink_to(root / "gone")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertTrue((root / ".lake/packages").is_symlink())

    def test_missing_packages_dir_still_returns_empty(self):
        with tempfile.TemporaryDirectory() as directory:
            root = self.make_root(directory)
            self.assertEqual(repair.repair(root), [])


if __name__ == "__main__":
    unittest.main()
