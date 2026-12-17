"""A cached module-times table with duplicate JSON keys is no baseline.

Plain ``json.loads`` keeps the last duplicate silently, so a corrupt cache
carrying two ``schema_version`` values, or two entries for one module,
loaded as whichever came last instead of being treated as no baseline like
every other malformed table.
"""

import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times


def load(text):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "module-times.json"
        path.write_text(text, encoding="utf-8")
        return module_times.load_table(path)


class DuplicateKeyTests(unittest.TestCase):
    def test_duplicate_module_key_is_no_baseline(self):
        self.assertIsNone(load(
            '{"schema_version": 1, "commit": null, "modules": {'
            '"ArkLib.Foo": {"seconds": 1, "decimals": 0},'
            ' "ArkLib.Foo": {"seconds": 999, "decimals": 0}}}'))

    def test_duplicate_schema_version_is_no_baseline(self):
        self.assertIsNone(load(
            '{"schema_version": 999, "schema_version": 1,'
            ' "commit": null, "modules": {}}'))

    def test_duplicate_entry_field_is_no_baseline(self):
        self.assertIsNone(load(
            '{"schema_version": 1, "commit": null, "modules": {'
            '"ArkLib.Foo": {"seconds": 1, "seconds": 999, "decimals": 0}}}'))

    def test_unique_keys_still_load(self):
        loaded = load(
            '{"schema_version": 1, "commit": null, "modules": {'
            '"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}}}')
        self.assertEqual(module_times.total_seconds(loaded), 1.5)


if __name__ == "__main__":
    unittest.main()
