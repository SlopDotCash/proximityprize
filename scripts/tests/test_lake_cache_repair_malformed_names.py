"""Malformed manifest names must fail lake-cache repair closed.

A git package name with only one guillemet (``«foo`` or ``foo»``) had the
stray quote stripped and the package named ``foo`` was quarantined as if
the manifest had named it, and a ``packagesDir`` containing a NUL byte
made every path probe return false, so repair reported a clean cache
instead of the malformed manifest it already rejects for package names.
"""

import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "cache_repair_names",
    Path(__file__).parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class MalformedNamesTest(unittest.TestCase):
    def repair_with(self, root, manifest):
        (root / "lake-manifest.json").write_text(
            json.dumps(manifest), encoding="utf-8")
        return repair.repair(root)

    def test_unbalanced_guillemet_name_is_rejected(self):
        for name in ("«foo", "foo»", "«fo»o»"):
            with self.subTest(name=name):
                with tempfile.TemporaryDirectory() as directory:
                    root = Path(directory)
                    cached = root / ".lake/packages/foo"
                    cached.mkdir(parents=True)
                    with self.assertRaises(ValueError):
                        self.repair_with(root, {"packages": [
                            {"type": "git", "name": name}]})
                    self.assertTrue(cached.is_dir())

    def test_nul_in_packages_dir_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".lake").mkdir()
            with self.assertRaises(ValueError):
                self.repair_with(root, {
                    "packages": [],
                    "packagesDir": ".lake/\u0000packages",
                })

    def test_balanced_guillemet_name_still_accepted(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / ".lake/packages").mkdir(parents=True)
            self.assertEqual(self.repair_with(root, {"packages": [
                {"type": "git", "name": "«foo-bar»"}]}), [])


if __name__ == "__main__":
    unittest.main()
