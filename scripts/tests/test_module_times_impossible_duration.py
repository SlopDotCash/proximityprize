"""A duration Lake cannot print must not poison the module-times table.

``Built ArkLib.Foo (999...9s)`` parsed to ``inf`` seconds and
``Built ArkLib.Bar (1.2345s)`` to 4 decimals; both entries were written
into the cached table, whose own loader then rejected the whole table as
corrupt on the next run -- one impossible log line discarding the entire
baseline. Lake reports whole milliseconds at finest, so neither spelling
is a measurement.
"""
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "module_times", Path(__file__).resolve().parents[1] / "module_times.py")
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class ModuleTimesImpossibleDurationTests(unittest.TestCase):
    def test_impossible_durations_are_not_recorded(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ArkLib").mkdir()
            for name in ("Foo", "Bar", "Baz"):
                (root / f"ArkLib/{name}.lean").write_text("", encoding="utf-8")
            log = root / "build.log"
            log.write_text(
                "Built ArkLib.Foo (" + "9" * 400 + "s)\n"
                "Built ArkLib.Bar (0.5ms)\n"
                "Built ArkLib.Bar (1.2345s)\n"
                "Built ArkLib.Baz (1.5s)\n",
                encoding="utf-8")
            built = module_times.parse_logs([log])
            self.assertEqual(sorted(built), ["ArkLib.Baz"])
            table = module_times.update_table(
                module_times.empty_table(), built, None, root)
            written = root / "table.json"
            written.write_text(json.dumps(table), encoding="utf-8")
            self.assertIsNotNone(module_times.load_table(written))


if __name__ == "__main__":
    unittest.main()
