#!/usr/bin/env python3
"""A symlinked packages dir must not let cache repair move outside trees.

`packagesDir` is validated lexically (no `..`, not absolute), but if
`.lake/packages` itself is a symlink to a directory outside the checkout,
`repair` happily quarantined (moved away) a "broken" package directory
from that outside tree.
"""
import importlib.util
import json
import os
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "cache_repair", Path(__file__).resolve().parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


@unittest.skipUnless(os.name == "posix", "symlinks need POSIX")
class CacheRepairSymlinkTests(unittest.TestCase):
    def test_symlinked_packages_dir_is_rejected_without_moving_anything(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            root = base / "checkout"
            outside = base / "outside-packages"
            (outside / "mathlib").mkdir(parents=True)
            (outside / "mathlib" / "keep.txt").write_text(
                "not a cache", encoding="utf-8")
            (root / ".lake").mkdir(parents=True)
            (root / ".lake" / "packages").symlink_to(outside)
            (root / "lake-manifest.json").write_text(json.dumps(
                {"packages": [{"type": "git", "name": "mathlib"}]}),
                encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertEqual(
                (outside / "mathlib" / "keep.txt").read_text(encoding="utf-8"),
                "not a cache")


if __name__ == "__main__":
    unittest.main()
