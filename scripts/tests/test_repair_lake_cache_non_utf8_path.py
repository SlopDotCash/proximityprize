"""A valid cached package under a non-UTF-8 checkout path passes repair.

Git prints the package's own path for ``rev-parse --show-toplevel``; when
the checkout lives under a directory whose name is not valid UTF-8, that
path carries raw non-UTF-8 bytes. Decoding git's output strictly raised
UnicodeDecodeError before the package was classified, so repair failed on
a healthy cache instead of leaving the valid package in place.
"""
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "cache_repair_non_utf8",
    Path(__file__).resolve().parents[1] / "repair-lake-cache.py")
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


@unittest.skipUnless(os.name == "posix", "non-UTF-8 paths need POSIX")
class CacheRepairNonUtf8PathTests(unittest.TestCase):
    def test_valid_package_under_non_utf8_root_is_kept(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(os.fsdecode(
                os.path.join(os.fsencode(directory), b"checkout-\xff")))
            package = root / ".lake" / "packages" / "Foo"
            package.mkdir(parents=True)
            subprocess.run(["git", "init", "-q", str(package)], check=True)
            subprocess.run(
                ["git", "-C", str(package), "-c", "user.email=t@example.com",
                 "-c", "user.name=t", "commit", "-q", "--allow-empty",
                 "-m", "x"],
                check=True)
            (root / "lake-manifest.json").write_text(
                json.dumps({"packages": [{"type": "git", "name": "Foo"}]}),
                encoding="utf-8")
            self.assertEqual(repair.repair(root), [])
            self.assertTrue((package / ".git").exists())


if __name__ == "__main__":
    unittest.main()
