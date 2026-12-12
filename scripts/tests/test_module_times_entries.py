#!/usr/bin/env python3
"""Regression tests for scripts/module_times.py module-entry validation.

`load_table` must treat a table with a malformed module entry as no
baseline (return None), like it already does for a missing, unreadable or
foreign-schema table. An entry the report cannot consume crashes it
instead: a missing `seconds` dies in `total_seconds` with `KeyError`, a
string `seconds` with `TypeError`, and a negative `decimals` in
`fmt_entry` with `ValueError` — while the table itself loads fine.
"""

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from module_times import load_table  # noqa: E402


def write_table(document):
    path = Path(tempfile.mktemp(suffix=".json"))
    path.write_text(json.dumps(document), encoding="utf-8")
    return path


def valid_document(modules=None):
    return {
        "schema_version": 1,
        "commit": None,
        "modules": modules if modules is not None else {
            "ArkLib.Fast": {"seconds": 1.0, "decimals": 1},
            "ArkLib.Slow": {"seconds": 12, "decimals": 0},
        },
    }


class LoadTableEntryTests(unittest.TestCase):
    def test_valid_entries_accepted(self):
        self.assertIsNotNone(load_table(write_table(valid_document())))

    def test_entry_missing_seconds_rejected(self):
        document = valid_document({"ArkLib.Foo": {"decimals": 1}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_with_string_seconds_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": "fast", "decimals": 1}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_with_bool_seconds_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": True, "decimals": 1}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_with_negative_seconds_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": -1.0, "decimals": 1}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_missing_decimals_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": 1.0}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_with_float_decimals_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": 1.0, "decimals": 1.0}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_with_bool_decimals_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": 1.0, "decimals": True}})
        self.assertIsNone(load_table(write_table(document)))

    def test_entry_with_negative_decimals_rejected(self):
        document = valid_document({"ArkLib.Foo": {"seconds": 1.0, "decimals": -1}})
        self.assertIsNone(load_table(write_table(document)))

    def test_non_dict_entry_rejected(self):
        document = valid_document({"ArkLib.Foo": "1.0s"})
        self.assertIsNone(load_table(write_table(document)))

    def test_one_bad_entry_rejects_the_whole_table(self):
        document = valid_document({
            "ArkLib.Fast": {"seconds": 1.0, "decimals": 1},
            "ArkLib.Bad": {"seconds": 2.0, "decimals": 0, "extra": None},
            "ArkLib.Broken": {"decimals": 1},
        })
        # The extra key is harmless; the missing `seconds` is what rejects it.
        self.assertIsNone(load_table(write_table(document)))

    def test_json_string_seconds_round_trip_rejected(self):
        # The path CI reads: a table file whose entry was hand-edited.
        document = valid_document({"ArkLib.Foo": {"seconds": "1.0", "decimals": 1}})
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "module-times.json"
            path.write_text(json.dumps(document), encoding="utf-8")
            self.assertIsNone(load_table(path))


if __name__ == "__main__":
    unittest.main()
