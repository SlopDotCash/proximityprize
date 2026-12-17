"""A BOM-prefixed build log or cached table is still readable.

A log captured through a Windows/PowerShell redirect starts with a UTF-8
BOM. Decoding it as plain utf-8 left ``\\ufeff`` before the first line, so
the line-anchored Built pattern missed the first caption and that
module's sample was silently dropped. The same BOM on the cached table
made ``load_table`` treat the whole baseline as corrupt and discard it.
"""
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "module_times_bom", Path(__file__).resolve().parents[1] / "module_times.py"
)
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)

BOM = b"\xef\xbb\xbf"


class BomModuleTimesTest(unittest.TestCase):
    def test_bom_log_keeps_first_caption(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_bytes(
                BOM + b"Built ArkLib.Foo (1.5s)\nBuilt ArkLib.Bar (2s)\n")
            built = module_times.parse_logs([path])
        self.assertEqual(built, {
            "ArkLib.Foo": {"seconds": 1.5, "decimals": 1},
            "ArkLib.Bar": {"seconds": 2.0, "decimals": 0},
        })

    def test_plain_log_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_bytes(b"Built ArkLib.Foo (1.5s)\n")
            built = module_times.parse_logs([path])
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_bom_table_loads(self):
        table = {"schema_version": 1, "commit": None,
                 "modules": {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}}}
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "table.json"
            path.write_bytes(BOM + json.dumps(table).encode())
            loaded = module_times.load_table(path)
        self.assertEqual(loaded, table)


if __name__ == "__main__":
    unittest.main()
