"""Tests for scripts/module_times.py table loading."""

import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))

import module_times


class LoadTableTests(unittest.TestCase):
    def write_table(self, modules):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        path = Path(directory.name) / "arklib-module-times.json"
        path.write_text(
            json.dumps({"schema_version": 1, "commit": None, "modules": modules}),
            encoding="utf-8",
        )
        return path

    def test_valid_table_loads(self):
        path = self.write_table({"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})
        table = module_times.load_table(path)
        self.assertIsNotNone(table)
        self.assertEqual(module_times.total_seconds(table), 1.5)

    def test_malformed_entries_are_treated_as_no_baseline(self):
        # load_table documents unreadable tables as "no baseline"; a
        # schema-version-1 table whose entries are malformed used to load
        # fine and then crash total_seconds with KeyError/TypeError.
        for modules in (
            {"ArkLib.Foo": {"decimals": 1}},
            {"ArkLib.Foo": {"seconds": "1.5", "decimals": 1}},
            {"ArkLib.Foo": {"seconds": True, "decimals": 1}},
            {"ArkLib.Foo": {"seconds": -1.0, "decimals": 1}},
            {"ArkLib.Foo": {"seconds": float("nan"), "decimals": 1}},
            {"ArkLib.Foo": {"seconds": 1.5, "decimals": "1"}},
            {"ArkLib.Foo": 1.5},
        ):
            with self.subTest(modules=modules):
                self.assertIsNone(module_times.load_table(self.write_table(modules)))


if __name__ == "__main__":
    unittest.main()
