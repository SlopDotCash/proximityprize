#!/usr/bin/env python3
"""Regression tests for scripts/module_times.py table loading.

`load_table` must accept only a genuine integer schema version: JSON `true`
parses to Python `True`, and `bool` subclasses `int` (`True == 1`), so a
plain `==` comparison would silently treat a malformed table as schema 1.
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


def valid_document(version=1):
    return {"schema_version": version, "commit": None, "modules": {}}


class LoadTableSchemaVersionTests(unittest.TestCase):
    def test_valid_integer_version_accepted(self):
        self.assertIsNotNone(load_table(write_table(valid_document(1))))

    def test_bool_true_rejected(self):
        self.assertIsNone(load_table(write_table(valid_document(True))))

    def test_bool_false_rejected(self):
        self.assertIsNone(load_table(write_table(valid_document(False))))

    def test_float_version_rejected(self):
        self.assertIsNone(load_table(write_table(valid_document(1.0))))

    def test_string_version_rejected(self):
        self.assertIsNone(load_table(write_table(valid_document("1"))))

    def test_other_integer_version_rejected(self):
        self.assertIsNone(load_table(write_table(valid_document(2))))

    def test_missing_version_rejected(self):
        document = valid_document()
        del document["schema_version"]
        self.assertIsNone(load_table(write_table(document)))

    def test_json_true_round_trip_rejected(self):
        # The path CI reads: a table file whose schema_version is JSON `true`.
        path = write_table(valid_document(True))
        self.assertIn("true", path.read_text(encoding="utf-8"))
        self.assertIsNone(load_table(path))


if __name__ == "__main__":
    unittest.main()
