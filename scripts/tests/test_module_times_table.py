"""A malformed module-times table must be treated as no baseline.

``load_table`` documents that an unreadable table returns ``None`` so the
update/report paths start afresh instead of failing the build.  That only
held for absent/corrupt-JSON/foreign-schema tables: a table whose module
entries are malformed (missing or non-numeric ``seconds``, a non-object
entry, negative/NaN seconds, an out-of-range ``decimals``) loaded fine and
then crashed ``total_seconds``/the report renderer, or silently poisoned
the compile-time sum.
"""

from __future__ import annotations

import json
import math
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from module_times import load_table, total_seconds  # noqa: E402


def write_table(tmp: str, modules: object) -> Path:
    path = Path(tmp) / "arklib-module-times.json"
    path.write_text(
        json.dumps({"schema_version": 1, "commit": None, "modules": modules}),
        encoding="utf-8",
    )
    return path


class LoadTableTest(unittest.TestCase):
    def test_valid_table_loads(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            path = write_table(
                tmp,
                {
                    "ArkLib.Fast": {"seconds": 1.0, "decimals": 1},
                    "ArkLib.New": {"seconds": 0.85, "decimals": 3},
                    "ArkLib.Slow": {"seconds": 12, "decimals": 0},
                },
            )
            table = load_table(path)
            self.assertIsNotNone(table)
            self.assertEqual(total_seconds(table), 13.85)

    def test_malformed_entries_are_no_baseline(self) -> None:
        malformed = {
            "missing seconds": {"ArkLib.Fast": {"decimals": 1}},
            "missing decimals": {"ArkLib.Fast": {"seconds": 1.0}},
            "string seconds": {"ArkLib.Fast": {"seconds": "12", "decimals": 0}},
            "entry not object": {"ArkLib.Fast": 12},
            "bool seconds": {"ArkLib.Fast": {"seconds": True, "decimals": 0}},
            "negative seconds": {"ArkLib.Fast": {"seconds": -5, "decimals": 0}},
            "nan seconds": {"ArkLib.Fast": {"seconds": math.nan, "decimals": 0}},
            "infinite seconds": {"ArkLib.Fast": {"seconds": math.inf, "decimals": 0}},
            "negative decimals": {"ArkLib.Fast": {"seconds": 1.0, "decimals": -1}},
            "huge decimals": {"ArkLib.Fast": {"seconds": 1.0, "decimals": 10**9}},
            "bool decimals": {"ArkLib.Fast": {"seconds": 1.0, "decimals": True}},
            "one bad among good": {
                "ArkLib.Fast": {"seconds": 1.0, "decimals": 1},
                "ArkLib.Slow": {"seconds": "12", "decimals": 0},
            },
        }
        for label, modules in malformed.items():
            with self.subTest(label=label), tempfile.TemporaryDirectory() as tmp:
                self.assertIsNone(load_table(write_table(tmp, modules)))


if __name__ == "__main__":
    unittest.main()
