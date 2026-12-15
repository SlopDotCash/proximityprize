"""A Built caption with trailing text is prose, not a timing sample.

Lake's caption ends at the duration. `TARGET_PATTERN` was anchored at
the start of the line but not at the end, so a line quoting
``Built ArkLib.Foo (999s) -- example`` (docstring or `#check` output
echoed into the build log) recorded a sample for a build that never
happened -- and, coming later in the log, overwrote the real sample.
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


class TrailingCaptionTests(unittest.TestCase):
    def parse(self, log):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_text(log)
            return module_times.parse_logs([path])

    def test_trailing_text_is_not_a_sample(self):
        built = self.parse(
            "Built ArkLib.Foo (1.5s)\n"
            "Built ArkLib.Foo (999s) -- quoted example, not a build\n"
            "Built ArkLib.Bar (999s)garbage\n"
        )
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_plain_and_progress_captions_still_count(self):
        built = self.parse(
            "✔ [1/5] Built ArkLib.Fast (1.0s)\n"
            "Built ArkLib.Slow (12s)  \n"
        )
        self.assertEqual(set(built), {"ArkLib.Fast", "ArkLib.Slow"})


if __name__ == "__main__":
    unittest.main()
