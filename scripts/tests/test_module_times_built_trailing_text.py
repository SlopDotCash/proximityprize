"""Only a whole Lake Built line is a timing sample.

The caption pattern was anchored at the line start but not at its end,
so a line quoting a caption with trailing text
(`Built ArkLib.Foo (999s) quoted in a warning`) recorded -- and, later
in the log, overwrote -- a sample Lake never printed.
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


class BuiltTrailingTextTests(unittest.TestCase):
    def parse(self, log):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_text(log)
            return module_times.parse_logs([path])

    def test_trailing_text_is_not_a_sample(self):
        built = self.parse(
            "Built ArkLib.Foo (1.5s)\n"
            "Built ArkLib.Foo (999s) quoted in a warning\n"
            "Built ArkLib.Bar (999s)extra\n"
        )
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_trailing_blanks_still_count(self):
        built = self.parse("Built ArkLib.Foo (1.5s)  \n")
        self.assertEqual(set(built), {"ArkLib.Foo"})


if __name__ == "__main__":
    unittest.main()
