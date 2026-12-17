"""The existing downstream-extensions mapping must refuse duplicate keys.

Plain ``json.loads`` keeps the last duplicate silently, so a mapping
carrying two targets for one module (e.g. from a bad merge) was trusted
as whichever target happened to come last, while
``remap_downstream_imports.py`` refuses duplicate keys in this same file.
"""

from pathlib import Path
import sys
import tempfile
import unittest


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import extract_downstream_extensions as extractor


class DuplicateMappingTests(unittest.TestCase):
    def test_duplicate_module_key_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            mapping = Path(directory) / "downstream-extensions.json"
            mapping.write_text(
                '{"ArkLib.Foo": "ArkLib.Extensions.Foo",'
                ' "ArkLib.Foo": "ArkLib.Extensions.Bar"}\n',
                encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "duplicate key"):
                extractor.load_existing_mapping(mapping)

    def test_valid_and_missing_mappings_still_load(self):
        with tempfile.TemporaryDirectory() as directory:
            mapping = Path(directory) / "downstream-extensions.json"
            self.assertEqual(extractor.load_existing_mapping(mapping), {})
            mapping.write_text(
                '{"ArkLib.Foo": "ArkLib.Extensions.Foo"}\n', encoding="utf-8")
            self.assertEqual(
                extractor.load_existing_mapping(mapping),
                {"ArkLib.Foo": "ArkLib.Extensions.Foo"})


if __name__ == "__main__":
    unittest.main()
