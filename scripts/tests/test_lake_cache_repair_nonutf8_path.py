#!/usr/bin/env python3
"""A healthy package under a non-UTF-8 checkout path stays healthy.

Git path names are arbitrary bytes, so `git rev-parse --show-toplevel`
for a package inside a directory whose name is not valid UTF-8 emits
bytes that strict UTF-8 decoding rejects. Decoding git's output
strictly crashed the repair with UnicodeDecodeError instead of
recognising the valid cached package and leaving it in place.
"""
import errno
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    'cache_repair', Path(__file__).resolve().parents[1] / 'repair-lake-cache.py')
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class CacheRepairNonUtf8PathTests(unittest.TestCase):
    @unittest.skipUnless(os.name == 'posix', 'byte path names need POSIX')
    def test_valid_package_under_non_utf8_root_is_preserved(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / os.fsdecode(b'repo-\xff')
            packages = root / '.lake/packages'
            try:
                packages.mkdir(parents=True)
            except OSError as error:
                if error.errno != errno.EILSEQ:
                    raise
                self.skipTest('filesystem cannot store non-UTF-8 names')
            (root / 'lake-manifest.json').write_text(json.dumps({
                'packages': [{'type': 'git', 'name': 'good'}]}),
                encoding="utf-8")
            package = packages / 'good'
            subprocess.run(['git', 'init', '-q', str(package)], check=True)
            subprocess.run(
                ['git', '-C', str(package), '-c', 'user.name=Test',
                 '-c', 'user.email=test@example.invalid', 'commit',
                 '--allow-empty', '-qm', 'test'], check=True)
            (package / 'artifact.olean').write_text(
                'cached artifact', encoding="utf-8")
            self.assertEqual(repair.repair(root), [])
            self.assertEqual(
                (package / 'artifact.olean').read_text(encoding="utf-8"),
                'cached artifact')


if __name__ == "__main__":
    unittest.main()
