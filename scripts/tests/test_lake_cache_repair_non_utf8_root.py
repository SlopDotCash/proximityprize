"""Cache repair must work when the checkout path is not valid UTF-8.

`git_output` decoded Git's output as strict UTF-8, but
`rev-parse --show-toplevel` echoes the checkout path as raw bytes, so a
checkout under a non-UTF-8 directory name raised UnicodeDecodeError
before any package was checked -- and `main()` only turns ValueError
into a clean refusal, so the repair died with a traceback and the broken
package stayed in place for Lake.
"""
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location(
    'cache_repair', Path(__file__).resolve().parents[1] / 'repair-lake-cache.py')
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class CacheRepairNonUtf8Root(unittest.TestCase):
    def test_repair_under_non_utf8_root(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(os.fsdecode(
                os.fsencode(directory) + b'/repo-\xff'))
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            (root / 'lake-manifest.json').write_text(json.dumps({
                'packages': [{'type': 'git', 'name': name}
                             for name in ('good', 'bad')]}), encoding="utf-8")
            good = packages / 'good'
            subprocess.run(['git', 'init', '-q', str(good)], check=True)
            subprocess.run(
                ['git', '-C', str(good), '-c', 'user.name=Test',
                 '-c', 'user.email=test@example.invalid', 'commit',
                 '--allow-empty', '-qm', 'test'], check=True)
            (good / 'artifact.olean').write_text(
                'cached artifact', encoding="utf-8")
            (packages / 'bad').mkdir()
            with mock.patch.object(repair.tempfile, 'mkdtemp',
                                   return_value=str(root / 'quarantine')):
                (root / 'quarantine').mkdir()
                self.assertEqual(repair.repair(root), ['bad'])
            self.assertEqual(
                (packages / 'good/artifact.olean').read_text(encoding="utf-8"),
                'cached artifact')
            self.assertFalse((packages / 'bad').exists())
            self.assertTrue((root / 'quarantine/bad').is_dir())


if __name__ == '__main__':
    unittest.main()
