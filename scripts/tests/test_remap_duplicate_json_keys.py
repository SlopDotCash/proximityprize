#!/usr/bin/env python3
"""Duplicate keys in the remap inputs must fail, not last-win silently.

`json.loads` keeps the last duplicate, so a duplicated module mapping in
downstream-extensions.json would remap downstream callers to whichever
target happened to come last.
"""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SCRIPT_DIR = Path(__file__).resolve().parents[1] / "integration"
sys.path.insert(0, str(SCRIPT_DIR))
spec = importlib.util.spec_from_file_location(
    "remap_downstream_imports_dup", SCRIPT_DIR / "remap_downstream_imports.py")
remap = importlib.util.module_from_spec(spec)
spec.loader.exec_module(remap)


class RemapDuplicateJsonKeysTests(unittest.TestCase):
    def test_duplicate_mapping_key_is_refused(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "downstream-extensions.json"
            path.write_text(
                '{"ArkLib.Old": "ArkLib.A", "ArkLib.Old": "ArkLib.B"}',
                encoding="utf-8")
            with self.assertRaisesRegex(SystemExit, "Duplicate key"):
                remap.load_json_no_duplicates(path)

    def test_plain_mapping_loads(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "downstream-extensions.json"
            path.write_text('{"ArkLib.Old": "ArkLib.A"}', encoding="utf-8")
            self.assertEqual(
                remap.load_json_no_duplicates(path), {"ArkLib.Old": "ArkLib.A"})


if __name__ == "__main__":
    unittest.main()
