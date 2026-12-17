"""Duplicate keys in lake-manifest.json must not redirect check-writing.

Plain ``json.loads`` keeps the last duplicate silently, so a manifest
spelling "packagesDir" twice imported (and ran) PolyFun's checker from
the second tree instead of the pinned one. A missing or malformed
manifest likewise tracebacked instead of exiting with the clean
refusal every other manifest problem in the script gets.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SPEC = importlib.util.spec_from_file_location(
    "check_writing_manifest",
    Path(__file__).resolve().parents[1] / "check-writing.py")
check_writing = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(check_writing)


class CheckWritingManifestTests(unittest.TestCase):
    def load_with(self, manifest_text):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            if manifest_text is not None:
                (root / "lake-manifest.json").write_text(
                    manifest_text, encoding="utf-8")
            with patch.object(check_writing, "ROOT", root):
                return check_writing.polyfun_scripts()

    def test_duplicate_packages_dir_is_refused_cleanly(self):
        with self.assertRaises(SystemExit) as caught:
            self.load_with(
                '{"packagesDir": ".lake/packages",'
                ' "packagesDir": "other"}')
        self.assertIn("duplicate key 'packagesDir'", str(caught.exception))

    def test_malformed_manifest_is_refused_cleanly(self):
        with self.assertRaises(SystemExit) as caught:
            self.load_with("not json")
        self.assertIn("cannot read lake-manifest.json",
                      str(caught.exception))

    def test_missing_manifest_is_refused_cleanly(self):
        with self.assertRaises(SystemExit) as caught:
            self.load_with(None)
        self.assertIn("cannot read lake-manifest.json",
                      str(caught.exception))

    def test_well_formed_manifest_still_imports_checker(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            scripts = root / ".lake/packages/PolyFun/scripts"
            scripts.mkdir(parents=True)
            (scripts / "polyfun_scripts.py").write_text(
                "MARKER = 'fixture'\n", encoding="utf-8")
            (root / "lake-manifest.json").write_text(
                '{"packagesDir": ".lake/packages"}', encoding="utf-8")
            try:
                with patch.object(check_writing, "ROOT", root):
                    module = check_writing.polyfun_scripts()
                self.assertEqual(module.MARKER, "fixture")
            finally:
                sys.modules.pop("polyfun_scripts", None)
                if str(scripts) in sys.path:
                    sys.path.remove(str(scripts))


if __name__ == "__main__":
    unittest.main()
