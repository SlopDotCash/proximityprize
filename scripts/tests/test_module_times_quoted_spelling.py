"""Quoted and plain spellings of one module are one timing entry.

`«ArkLib».Foo` and `ArkLib.«Foo»` name the module in `ArkLib/Foo.lean`,
the same canonicalisation the dependency-graph generator applies. The
escaped-root caption failed the prefix check and was dropped, and a
quoted spelling beside the plain one kept two table entries for one
source file, double-counting its compile time in the total.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times  # noqa: E402


class ModuleTimesQuotedSpellingTests(unittest.TestCase):
    def test_canonical_spelling(self):
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo»"),
                         "ArkLib.Foo")
        self.assertEqual(module_times.canonical_module("«ArkLib».Foo"),
                         "ArkLib.Foo")
        # A dot or space inside the quotes is part of the component.
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo.Bar»"),
                         "ArkLib.«Foo.Bar»")
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo Bar»"),
                         "ArkLib.«Foo Bar»")

    def test_parse_logs_collapses_spellings(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.Foo (2.0s)\n"
                           "Built ArkLib.«Foo» (3.0s)\n"
                           "Built «ArkLib».Bar (1.0s)\n",
                           encoding="utf-8")
            built = module_times.parse_logs([log])
            self.assertEqual(sorted(built), ["ArkLib.Bar", "ArkLib.Foo"])
            # The later caption is the newer sample of the same module.
            self.assertEqual(built["ArkLib.Foo"]["seconds"], 3.0)

    def test_cached_spellings_collapse_to_one_entry(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo.lean").touch()
            table = module_times.empty_table()
            table["modules"] = {
                "ArkLib.Foo": {"seconds": 2.0, "decimals": 1},
                "ArkLib.«Foo»": {"seconds": 3.0, "decimals": 1},
            }
            path = root / "table.json"
            path.write_text(json.dumps(table), encoding="utf-8")
            loaded = module_times.load_table(path)
            self.assertEqual(list(loaded["modules"]), ["ArkLib.Foo"])
            updated = module_times.update_table(table, {}, None, root)
            self.assertEqual(list(updated["modules"]), ["ArkLib.Foo"])
            self.assertEqual(module_times.total_seconds(updated), 3.0)

    def test_aliasing_quoted_components_stay_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.«..».Foo (999s)\n"
                           "Built ArkLib.«a/b» (999s)\n"
                           "Built ArkLib.Foo (2.0s)\n", encoding="utf-8")
            self.assertEqual(list(module_times.parse_logs([log])),
                             ["ArkLib.Foo"])


if __name__ == "__main__":
    unittest.main()
