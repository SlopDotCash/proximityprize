"""A Built caption with trailing prose is not a Lake timing sample.

Lake's caption ends at the closing paren. A line at line start such as
``Built ArkLib.Foo (999s) -- quoted example`` is prose quoting a
caption; recording it overwrote the real sample earlier in the log.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "module_times_trailing", Path(__file__).resolve().parents[1] / "module_times.py"
)
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class BuiltTrailingTests(unittest.TestCase):
    def parse(self, log):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_text(log)
            return module_times.parse_logs([path])

    def test_trailing_prose_is_not_a_sample(self):
        built = self.parse(
            "Built ArkLib.Foo (1.5s)\n"
            "Built ArkLib.Foo (999s) -- quoted example\n"
            "✔ [2/5] Built ArkLib.Bar (2s) and then some\n"
        )
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_plain_and_padded_captions_still_count(self):
        built = self.parse("Built ArkLib.Foo (1.5s)  \n⚠ [2/5] Built ArkLib.Bar (12s)\n")
        self.assertEqual(set(built), {"ArkLib.Foo", "ArkLib.Bar"})


if __name__ == "__main__":
    unittest.main()
