import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import module_times


class BomLog(unittest.TestCase):
    def parse(self, text):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_bytes(text.encode("utf-8-sig"))
            return module_times.parse_logs([log])

    def test_first_caption_after_bom_is_read(self):
        built = self.parse(
            "Built ArkLib.Foo (1.2s)\nBuilt ArkLib.Bar (300ms)\n")
        self.assertEqual(built, {
            "ArkLib.Foo": {"seconds": 1.2, "decimals": 1},
            "ArkLib.Bar": {"seconds": 0.3, "decimals": 3}})

    def test_quoted_caption_after_bom_still_records_nothing(self):
        built = self.parse(
            "warning: Built ArkLib.Baz (9s)\nBuilt ArkLib.Qux (2s)\n")
        self.assertEqual(list(built), ["ArkLib.Qux"])


if __name__ == "__main__":
    unittest.main()
