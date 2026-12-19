"""A cached package at the wrong revision is not a repaired cache.

`repair` checked only that a cached git package's HEAD was some
commit. A cache restored from an older manifest holds a perfectly
healthy checkout at the previous revision, so it was reported
repaired-clean and left in place, although the manifest pins a
different `rev` -- Lake then builds against, or fails on, a revision
the manifest does not pin. A package whose HEAD is not the pinned
revision must be quarantined like any other broken cache entry; a
package at the pinned revision is preserved.
"""
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location(
    'cache_repair_rev', Path(__file__).resolve().parents[1] / 'repair-lake-cache.py')
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class CacheRepairRevisionTests(unittest.TestCase):
    def test_wrong_revision_is_quarantined_and_pinned_is_kept(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            heads = {}
            for name in ('pinned', 'stale'):
                path = packages / name
                subprocess.run(['git', 'init', '-q', str(path)], check=True)
                subprocess.run(
                    ['git', '-C', str(path), '-c', 'user.name=Test',
                     '-c', 'user.email=test@example.invalid', 'commit',
                     '--allow-empty', '-qm', 'test'], check=True)
                heads[name] = subprocess.run(
                    ['git', '-C', str(path), 'rev-parse', 'HEAD'],
                    check=True, capture_output=True, text=True).stdout.strip()
                (path / 'artifact.olean').write_text('cached', encoding='utf-8')
            (root / 'lake-manifest.json').write_text(json.dumps({'packages': [
                {'type': 'git', 'name': 'pinned', 'rev': heads['pinned']},
                {'type': 'git', 'name': 'stale', 'rev': '0' * 40},
            ]}), encoding='utf-8')
            with mock.patch.object(repair.tempfile, 'mkdtemp',
                                   return_value=str(root / 'quarantine')):
                (root / 'quarantine').mkdir()
                self.assertEqual(repair.repair(root), ['stale'])
            self.assertTrue((packages / 'pinned/artifact.olean').is_file())
            self.assertFalse((packages / 'stale').exists())
            self.assertTrue((root / 'quarantine/stale/artifact.olean').is_file())


if __name__ == '__main__':
    unittest.main()
