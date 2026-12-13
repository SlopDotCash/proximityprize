"""Only Lake's own ASCII caption spelling is a timing sample.

``\\d`` and ``\\s`` match Unicode decimal digits and spaces beyond
ASCII, and ``float`` parses e.g. the Arabic-Indic ``١٢`` as 12, so a
quoted caption spelled with those digits (or a non-breaking/em space)
recorded -- and, later in the log, overwrote -- a sample for a build
Lake never printed. Lake writes plain ASCII digits and blanks.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "module_times_ascii", Path(__file__).resolve().parents[1] / "module_times.py"
)
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class AsciiCaptionTests(unittest.TestCase):
    def parse(self, log):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "log.txt"
            path.write_text(log, encoding="utf-8")
            return module_times.parse_logs([path])

    def test_unicode_digit_duration_is_not_a_sample(self):
        built = self.parse(
            "Built ArkLib.Foo (1.5s)\n"
            "Built ArkLib.Foo (١٢s)\n"
            "Built ArkLib.Bar (１２.５s)\n"
            "[١/٥] Built ArkLib.Baz (2s)\n"
        )
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.5, "decimals": 1}})

    def test_unicode_space_caption_is_not_a_sample(self):
        built = self.parse(
            "Built\u00a0ArkLib.Foo (2s)\n"
            "\u2003Built ArkLib.Bar (2s)\n"
        )
        self.assertEqual(built, {})

    def test_lake_ascii_caption_still_counts(self):
        built = self.parse(
            "✔ [1/5] Built ArkLib.Fast (1.0s)\n"
            "\tBuilt ArkLib.Slow (850ms)\n"
        )
        self.assertEqual(set(built), {"ArkLib.Fast", "ArkLib.Slow"})


if __name__ == "__main__":
    unittest.main()
