"""A corrupt restored package must not poison every subsequent CI attempt."""
import importlib.util
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

spec = importlib.util.spec_from_file_location(
    'cache_repair', Path(__file__).resolve().parents[1] / 'repair-lake-cache.py')
repair = importlib.util.module_from_spec(spec)
spec.loader.exec_module(repair)


class CacheRepair(unittest.TestCase):
    def test_preserves_valid_cache_and_quarantines_broken_heads(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            names = ['good', 'bad', 'missing', 'no-git']
            (root / 'lake-manifest.json').write_text(json.dumps({
                'packages': [{'type': 'git', 'name': name} for name in names]}), encoding="utf-8")
            for name in ['good', 'bad']:
                path = packages / name
                subprocess.run(['git', 'init', '-q', str(path)], check=True)
                subprocess.run(['git', '-C', str(path), '-c', 'user.name=Test',
                                '-c', 'user.email=test@example.invalid', 'commit',
                                '--allow-empty', '-qm', 'test'], check=True)
                (path / 'artifact.olean').write_text('cached artifact', encoding="utf-8")
            (packages / 'bad/.git/HEAD').write_text('ref: refs/heads/nonexistent\n', encoding="utf-8")
            (packages / 'no-git').mkdir()
            # A parent Git repository must not make no-git look healthy.
            subprocess.run(['git', 'init', '-q', str(root)], check=True)
            with mock.patch.object(repair.tempfile, 'mkdtemp',
                                            return_value=str(root / 'quarantine')):
                (root / 'quarantine').mkdir()
                self.assertEqual(repair.repair(root), ['bad', 'no-git'])
            self.assertEqual((packages / 'good/artifact.olean').read_text(encoding="utf-8"), 'cached artifact')
            self.assertFalse((packages / 'bad').exists())
            self.assertEqual((root / 'quarantine/bad/artifact.olean').read_text(encoding="utf-8"), 'cached artifact')
            self.assertEqual(repair.repair(root), [])

    def test_empty_package_name_does_not_quarantine_packages_dir(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            (packages / 'cached-artifact').write_text('keep', encoding="utf-8")
            (root / 'lake-manifest.json').write_text(json.dumps(
                {'packages': [{'type': 'git', 'name': name}
                              for name in ('', '«»')]}), encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertEqual(
                (packages / 'cached-artifact').read_text(encoding="utf-8"), 'keep')

    def test_packages_dir_outside_root_is_rejected_without_moving_anything(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / 'repo'
            outside = Path(directory) / 'outside'
            (outside / 'bad').mkdir(parents=True)
            root.mkdir()
            for packages_dir in ('../outside', str(outside), '', '.'):
                (root / 'lake-manifest.json').write_text(json.dumps({
                    'packagesDir': packages_dir,
                    'packages': [{'type': 'git', 'name': 'bad'}]}), encoding="utf-8")
                with self.assertRaises(ValueError):
                    repair.repair(root)
                self.assertTrue((outside / 'bad').is_dir())

    def test_packages_dir_symlink_outside_root_is_rejected(self):
        # The lexical packagesDir check rejects "../outside", but a
        # restored cache can hold `.lake` itself as a symlink, so the
        # resolved packages directory must stay inside the root too --
        # otherwise quarantine moves directories outside the checkout.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory) / 'repo'
            outside = Path(directory) / 'outside'
            (outside / 'packages/bad').mkdir(parents=True)
            root.mkdir()
            (root / '.lake').symlink_to(outside, target_is_directory=True)
            (root / 'lake-manifest.json').write_text(json.dumps({
                'packagesDir': '.lake/packages',
                'packages': [{'type': 'git', 'name': 'bad'}]}), encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertTrue((outside / 'packages/bad').is_dir())

    def test_empty_package_name_is_rejected_without_moving_packages_dir(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            (packages / 'keep.txt').write_text('cached', encoding="utf-8")
            for name in ('', '«»'):
                (root / 'lake-manifest.json').write_text(json.dumps({
                    'packages': [{'type': 'git', 'name': name}]}), encoding="utf-8")
                with self.assertRaises(ValueError):
                    repair.repair(root)
                self.assertEqual((packages / 'keep.txt').read_text(encoding="utf-8"), 'cached')

    def test_quarantines_a_dangling_symlink_package(self):
        # A restored cache can hold a package path that is a symlink whose
        # target is gone. Path.exists() is False for it, so it read as
        # "not cached yet" and stayed in place, where Lake's fetch then
        # fails because the path is already taken.
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            (root / 'lake-manifest.json').write_text(json.dumps({
                'packages': [{'type': 'git', 'name': 'dangling'}]}), encoding="utf-8")
            (packages / 'dangling').symlink_to(root / 'gone')
            with mock.patch.object(repair.tempfile, 'mkdtemp',
                                            return_value=str(root / 'quarantine')):
                (root / 'quarantine').mkdir()
                self.assertEqual(repair.repair(root), ['dangling'])
            self.assertFalse((packages / 'dangling').is_symlink())
            self.assertTrue((root / 'quarantine/dangling').is_symlink())

    def test_missing_manifest_or_packages_dir_returns_empty(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.assertEqual(repair.repair(root), [])
            (root / 'lake-manifest.json').write_text(
                json.dumps({'packages': []}), encoding="utf-8")
            self.assertEqual(repair.repair(root), [])

    def test_refuses_a_manifest_listing_one_package_twice(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            packages = root / '.lake/packages'
            packages.mkdir(parents=True)
            (packages / 'bad').mkdir()
            (root / 'lake-manifest.json').write_text(json.dumps({
                'packages': [{'type': 'git', 'name': 'bad'},
                             {'type': 'git', 'name': '\u00abbad\u00bb'}]}), encoding="utf-8")
            with self.assertRaises(ValueError):
                repair.repair(root)
            self.assertTrue((packages / 'bad').is_dir())

    def test_refuses_a_package_listed_under_two_types(self):
        # The duplicate check tracks every entry, not only git ones: the
        # same name once as git and once as path (either order) is the
        # same malformed manifest as git+git, and nothing moves.
        for entries in (
                [{'type': 'git', 'name': 'bad'}, {'type': 'path', 'name': 'bad'}],
                [{'type': 'path', 'name': 'bad'}, {'type': 'git', 'name': '«bad»'}],
                [{'type': 'path', 'name': 'bad'}, {'type': 'path', 'name': 'bad'}]):
            with tempfile.TemporaryDirectory() as directory:
                root = Path(directory)
                packages = root / '.lake/packages'
                packages.mkdir(parents=True)
                (packages / 'bad').mkdir()
                (root / 'lake-manifest.json').write_text(
                    json.dumps({'packages': entries}), encoding="utf-8")
                with self.assertRaises(ValueError):
                    repair.repair(root)
                self.assertTrue((packages / 'bad').is_dir())


if __name__ == '__main__':
    unittest.main()
