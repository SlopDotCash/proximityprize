"""A quoted component carrying a colon or guillemet keeps its quotes.

`is_module` is quote-aware: the colon in `ArkLib.«Foo:bar»` (the module
in `ArkLib/Foo:bar.lean`) is part of the component, not a facet
separator, so the quoted spelling is a module. But `parse_logs` and
`load_table` canonicalise first, and `canonical_module` stripped the
quotes from any component without a dot or space -- turning the caption
into `ArkLib.Foo:bar`, which `is_module` then dropped as a facet
caption, and rejecting a cached table holding the entry as corrupt.
`ArkLib.«Foo«Bar»` lost its sample the same way: stripping left a bare
`«`, which `is_module` rejects outside quotes.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times  # noqa: E402


class ModuleTimesQuotedColonTests(unittest.TestCase):
    def test_canonical_spelling_keeps_needed_quotes(self):
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo:bar»"),
                         "ArkLib.«Foo:bar»")
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo«Bar»"),
                         "ArkLib.«Foo«Bar»")
        # Plain, dotted, and spaced components canonicalise as before.
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo»"),
                         "ArkLib.Foo")
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo.Bar»"),
                         "ArkLib.«Foo.Bar»")
        self.assertEqual(module_times.canonical_module("ArkLib.«Foo Bar»"),
                         "ArkLib.«Foo Bar»")

    def test_parse_logs_records_quoted_colon_caption(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text("Built ArkLib.«Foo:bar» (2.0s)\n"
                           "Built ArkLib.«Foo«Bar» (3.0s)\n"
                           # A real facet caption is still not a module,
                           # and neither are the aliasing quoted forms.
                           "Built ArkLib.Foo:c.o (999s)\n"
                           "Built ArkLib.«a/b» (999s)\n"
                           "Built ArkLib.«Foo»Bar» (999s)\n",
                           encoding="utf-8")
            built = module_times.parse_logs([log])
            self.assertEqual(sorted(built),
                             ["ArkLib.«Foo:bar»", "ArkLib.«Foo«Bar»"])
            self.assertEqual(built["ArkLib.«Foo:bar»"]["seconds"], 2.0)

    def test_cached_quoted_colon_entry_is_retained(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            (root / "ArkLib" / "Foo:bar.lean").touch()
            table = module_times.empty_table()
            table["modules"] = {
                "ArkLib.«Foo:bar»": {"seconds": 2.0, "decimals": 1},
            }
            path = root / "table.json"
            path.write_text(json.dumps(table), encoding="utf-8")
            loaded = module_times.load_table(path)
            self.assertIsNotNone(loaded)
            self.assertEqual(list(loaded["modules"]), ["ArkLib.«Foo:bar»"])
            updated = module_times.update_table(table, {}, None, root)
            self.assertEqual(list(updated["modules"]), ["ArkLib.«Foo:bar»"])


if __name__ == "__main__":
    unittest.main()
