"""A package symlink to a valid outside checkout is not a cache entry."""
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "cache_repair", Path(__file__).resolve().parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


@unittest.skipUnless(os.name == "posix", "symlinks need POSIX")
class CacheRepairPackageSymlinkTests(unittest.TestCase):
    def test_symlinked_package_is_quarantined(self):
        with tempfile.TemporaryDirectory() as directory:
            base = Path(directory)
            outside = base / "outside-mathlib"
            outside.mkdir()
            subprocess.run(["git", "init", "-q", str(outside)], check=True)
            subprocess.run(
                ["git", "-C", str(outside), "-c", "user.email=t@example.com",
                 "-c", "user.name=t", "commit", "-q", "--allow-empty", "-m", "x"],
                check=True)
            root = base / "checkout"
            packages = root / ".lake/packages"
            packages.mkdir(parents=True)
            (packages / "mathlib").symlink_to(outside, target_is_directory=True)
            (root / "lake-manifest.json").write_text(json.dumps(
                {"packages": [{"type": "git", "name": "mathlib"}]}),
                encoding="utf-8")
            self.assertEqual(repair.repair(root), ["mathlib"])
            self.assertFalse((packages / "mathlib").is_symlink())
            self.assertTrue((outside / ".git").is_dir())


if __name__ == "__main__":
    unittest.main()
