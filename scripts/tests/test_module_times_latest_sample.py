"""The newest build-log sample for a module wins in parse_logs."""

import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR))
import module_times


class LatestSampleTests(unittest.TestCase):
    def test_later_log_overlays_earlier_sample(self):
        with tempfile.TemporaryDirectory() as tmp:
            library = Path(tmp) / "library_build.log"
            test = Path(tmp) / "test_path.log"
            library.write_text("Built ArkLib.Foo (10s)\n", encoding="utf-8")
            test.write_text("Built ArkLib.Foo (2s)\n", encoding="utf-8")
            built = module_times.parse_logs([library, test])
        self.assertEqual(built, {"ArkLib.Foo": {"seconds": 2.0, "decimals": 0}})


if __name__ == "__main__":
    unittest.main()
