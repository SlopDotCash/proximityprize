#!/usr/bin/env python3
"""A checkout under a non-UTF-8 path must not crash the cache repair.

``git_output`` decoded git's stdout as strict UTF-8, but
``rev-parse --show-toplevel`` echoes the package path back raw: under
a directory whose name is not valid UTF-8 that raised
UnicodeDecodeError out of ``repair`` (``main`` only catches
ValueError), so a healthy cached package crashed the repair with a
traceback instead of being classified.
"""
import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).resolve().parents[1] / "repair-lake-cache.py"
spec = importlib.util.spec_from_file_location("repair_lake_cache", SCRIPT)
repair_lake_cache = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair_lake_cache)


class RepairLakeCacheNonUtf8Tests(unittest.TestCase):
    def test_healthy_package_under_non_utf8_path(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(os.fsdecode(os.fsencode(tmp) + b"/bad-\xff"))
            package = root / ".lake" / "packages" / "pkg"
            package.mkdir(parents=True)
            (root / "lake-manifest.json").write_text(json.dumps({
                "packagesDir": ".lake/packages",
                "packages": [{"type": "git", "name": "pkg"}],
            }), encoding="utf-8")
            subprocess.run(["git", "init", "-q"], cwd=package, check=True)
            subprocess.run(["git", "config", "user.email", "t@example.com"],
                           cwd=package, check=True)
            subprocess.run(["git", "config", "user.name", "t"],
                           cwd=package, check=True)
            subprocess.run(["git", "commit", "-q", "--allow-empty",
                            "-m", "init"], cwd=package, check=True)
            self.assertEqual(repair_lake_cache.repair(root), [])
            self.assertTrue(package.is_dir())


if __name__ == "__main__":
    unittest.main()
