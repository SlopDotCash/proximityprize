"""A module-times table whose entries total to infinity is corrupt.

Each entry is validated finite on its own, but two entries near the
float maximum sum to inf: load_table accepted such a table as a valid
baseline and the report printed an infinite compile time, and an
update could write one that the next load would reject wholesale.
"""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times

HUGE = 1e308


def table_file(folder, modules):
    path = Path(folder) / "times.json"
    path.write_text(json.dumps({
        "schema_version": 1, "commit": None,
        "modules": {name: {"seconds": seconds, "decimals": 0}
                    for name, seconds in modules.items()},
    }), encoding="utf-8")
    return path


class NonFiniteTotalTests(unittest.TestCase):
    def test_load_rejects_entries_totalling_to_infinity(self):
        with tempfile.TemporaryDirectory() as folder:
            path = table_file(folder, {"ArkLib.A": HUGE, "ArkLib.B": HUGE})
            self.assertIsNone(module_times.load_table(path))

    def test_load_accepts_a_finite_total(self):
        with tempfile.TemporaryDirectory() as folder:
            path = table_file(folder, {"ArkLib.A": HUGE, "ArkLib.B": 1.0})
            loaded = module_times.load_table(path)
            self.assertIsNotNone(loaded)
            self.assertEqual(set(loaded["modules"]), {"ArkLib.A", "ArkLib.B"})

    def test_update_refuses_to_write_a_nonfinite_total(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "A.lean").write_text("", encoding="utf-8")
            (root / "ArkLib" / "B.lean").write_text("", encoding="utf-8")
            huge = "1" + "0" * 308
            log = root / "build.log"
            log.write_text(
                f"Built ArkLib.A ({huge}s)\nBuilt ArkLib.B ({huge}s)\n",
                encoding="utf-8")
            table = root / "times.json"
            argv = ["module_times.py", "update", str(table),
                    "--root", str(root), str(log)]
            with mock.patch.object(sys, "argv", argv):
                with self.assertRaises(SystemExit):
                    module_times.main()
            self.assertFalse(table.exists())


if __name__ == "__main__":
    unittest.main()
