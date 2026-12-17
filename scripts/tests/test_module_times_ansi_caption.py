import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times


class AnsiCaption(unittest.TestCase):
    def parse(self, text):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(text, encoding="utf-8")
            return module_times.parse_logs([log])

    def test_coloured_status_symbol_caption_is_read(self):
        built = self.parse(
            "\x1b[32m✔\x1b[0m [1/2] Built ArkLib.Foo (1.2s)\n")
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 1.2,
                                                "decimals": 1}})

    def test_coloured_built_word_caption_is_read(self):
        built = self.parse("\x1b[1mBuilt\x1b[0m ArkLib.Bar (300ms)\n")
        self.assertEqual(built, {"ArkLib.Bar": {"seconds": 0.3,
                                                "decimals": 3}})

    def test_quoted_caption_still_records_nothing(self):
        built = self.parse(
            "warning: \x1b[32mBuilt ArkLib.Baz (9s)\x1b[0m\n"
            "Built ArkLib.Qux (2s)\n")
        self.assertEqual(list(built), ["ArkLib.Qux"])


if __name__ == "__main__":
    unittest.main()
