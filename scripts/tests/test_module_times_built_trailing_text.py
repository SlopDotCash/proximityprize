"""Only a whole Lake Built caption is a timing sample.

`TARGET_PATTERN` was anchored at the start of the line but not at the
end, so a line that merely begins with a quoted caption and continues
as prose -- ``Built ArkLib.Foo (999s) was the example`` echoed by a
docstring or ``#eval`` -- recorded a timing sample for a build that
never happened, and coming later in the log overwrote the real sample.
Lake prints nothing after the duration, so the caption must end the
line (trailing blanks aside).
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
            path.write_text(log, encoding="utf-8")
            return module_times.parse_logs([path])

    def test_caption_with_trailing_prose_is_not_a_sample(self):
        built = self.parse(
            "Built ArkLib.Foo (1.5s)\n"
            "Built ArkLib.Foo (999s) was the example\n"
            "Built ArkLib.Bar (2s) -- see the docs\n"
        )
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_caption_ending_the_line_still_counts(self):
        built = self.parse(
            "\u2714 [1/5] Built ArkLib.Fast (1.0s)  \n"
            "Built ArkLib.Slow (12s)\n"
        )
        self.assertEqual(set(built), {"ArkLib.Fast", "ArkLib.Slow"})


if __name__ == "__main__":
    unittest.main()
