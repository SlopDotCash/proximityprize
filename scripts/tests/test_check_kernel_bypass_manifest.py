"""check-kernel-bypass must refuse a duplicate-key or unreadable manifest.

Plain `json.loads` keeps the last duplicate silently, so a
`lake-manifest.json` carrying two `packagesDir` values imported (and
ran) PolyFun's checker from the second tree while a reader of the
manifest saw the first. A missing or malformed manifest likewise
escaped as a raw traceback instead of the script's clean refusal.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    'check_kernel_bypass', SCRIPTS / 'check-kernel-bypass.py')
checker = importlib.util.module_from_spec(spec)
spec.loader.exec_module(checker)


class ManifestTests(unittest.TestCase):
    def run_with_manifest(self, text):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            if text is not None:
                (root / 'lake-manifest.json').write_text(text, encoding='utf-8')
            with mock.patch.object(checker, 'ROOT', root):
                with self.assertRaises(SystemExit) as caught:
                    checker.polyfun_scripts()
            return str(caught.exception)

    def test_duplicate_packages_dir_is_refused(self):
        message = self.run_with_manifest(
            '{"packagesDir": ".lake/packages", "packagesDir": "evil"}')
        self.assertIn("duplicate key 'packagesDir'", message)

    def test_malformed_manifest_is_a_clean_refusal(self):
        message = self.run_with_manifest('{not json')
        self.assertIn('cannot read lake-manifest.json', message)

    def test_missing_manifest_is_a_clean_refusal(self):
        message = self.run_with_manifest(None)
        self.assertIn('cannot read lake-manifest.json', message)

    def test_valid_manifest_still_imports_the_checker(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            scripts = root / '.lake' / 'packages' / 'PolyFun' / 'scripts'
            scripts.mkdir(parents=True)
            (scripts / 'polyfun_scripts.py').write_text(
                'MARKER = "pinned"\n', encoding='utf-8')
            (root / 'lake-manifest.json').write_text(
                '{"packagesDir": ".lake/packages"}', encoding='utf-8')
            sys.modules.pop('polyfun_scripts', None)
            try:
                with mock.patch.object(checker, 'ROOT', root):
                    module = checker.polyfun_scripts()
                self.assertEqual('pinned', module.MARKER)
            finally:
                sys.modules.pop('polyfun_scripts', None)
                if str(scripts) in sys.path:
                    sys.path.remove(str(scripts))


if __name__ == '__main__':
    unittest.main()
