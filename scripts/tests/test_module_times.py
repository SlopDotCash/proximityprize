#!/usr/bin/env python3
"""Tests for scripts/module_times.py table loading.

`load_table` must accept only a genuine integer schema version: JSON `true`
parses to Python `True`, and `bool` subclasses `int` (`True == 1`), so a
plain `==` comparison would silently treat a malformed table as schema 1.
"""

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))

import module_times  # noqa: E402
from module_times import load_table  # noqa: E402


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


def write_document(test_case, document):
    directory = tempfile.TemporaryDirectory()
    test_case.addCleanup(directory.cleanup)
    path = Path(directory.name) / "arklib-module-times.json"
    path.write_text(json.dumps(document), encoding="utf-8")
    return path


def valid_document(version=1):
    return {"schema_version": version, "commit": None, "modules": {}}


class LoadTableSchemaVersionTests(unittest.TestCase):
    def test_valid_integer_version_accepted(self):
        self.assertIsNotNone(load_table(write_document(self, valid_document(1))))

    def test_bool_true_rejected(self):
        self.assertIsNone(load_table(write_document(self, valid_document(True))))

    def test_bool_false_rejected(self):
        self.assertIsNone(load_table(write_document(self, valid_document(False))))

    def test_float_version_rejected(self):
        self.assertIsNone(load_table(write_document(self, valid_document(1.0))))

    def test_string_version_rejected(self):
        self.assertIsNone(load_table(write_document(self, valid_document("1"))))

    def test_other_integer_version_rejected(self):
        self.assertIsNone(load_table(write_document(self, valid_document(2))))

    def test_missing_version_rejected(self):
        document = valid_document()
        del document["schema_version"]
        self.assertIsNone(load_table(write_document(self, document)))

    def test_json_true_round_trip_rejected(self):
        # The path CI reads: a table file whose schema_version is JSON `true`.
        path = write_document(self, valid_document(True))
        self.assertIn("true", path.read_text(encoding="utf-8"))
        self.assertIsNone(load_table(path))


class UpdateMissingLogTests(unittest.TestCase):
    def test_update_fails_when_a_named_log_is_missing(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            table = root / "arklib-module-times.json"
            before = json.dumps(
                {"schema_version": 1, "commit": "a" * 40, "modules": {}}
            )
            table.write_text(before, encoding="utf-8")
            present = root / "present.log"
            present.write_text("Built ArkLib.Foo (1.5s)", encoding="utf-8")
            missing = root / "missing.log"
            argv = sys.argv
            sys.argv = [
                "module_times.py",
                "update",
                str(table),
                "--commit",
                "b" * 40,
                str(present),
                str(missing),
            ]
            error = io.StringIO()
            try:
                with contextlib.redirect_stderr(error), self.assertRaises(SystemExit) as raised:
                    module_times.main()
            finally:
                sys.argv = argv
            self.assertNotEqual(raised.exception.code, 0)
            self.assertIn(f"build log not found: {missing}", error.getvalue())
            self.assertEqual(table.read_text(encoding="utf-8"), before)


if __name__ == "__main__":
    unittest.main()
