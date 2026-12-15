"""A duration spelling Lake's formatter cannot print is not a sample.

Lake prints whole milliseconds below 1s, one decimal from 1s to 10s, and
whole seconds above 10s. Captions such as ``1500ms``, ``0.5s``, ``5s``,
``5.55s``, ``15.5s`` or ``01.5s`` were nevertheless recorded as compile
times, overwriting the real sample for the module later in the log.
"""
import importlib.util
from pathlib import Path
import tempfile
import unittest

spec = importlib.util.spec_from_file_location(
    "module_times", Path(__file__).resolve().parents[1] / "module_times.py")
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class ModuleTimesLakeDurationFormatTests(unittest.TestCase):
    def test_only_lake_spellings_are_recorded(self):
        with tempfile.TemporaryDirectory() as directory:
            log = Path(directory) / "build.log"
            log.write_text(
                "Built ArkLib.Ms (250ms)\n"
                "Built ArkLib.OneDecimal (1.5s)\n"
                "Built ArkLib.Ten (10.0s)\n"
                "Built ArkLib.Long (15s)\n"
                "Built ArkLib.MsOverflow (1500ms)\n"
                "Built ArkLib.SubSecond (0.5s)\n"
                "Built ArkLib.NoDecimal (5s)\n"
                "Built ArkLib.TwoDecimals (5.55s)\n"
                "Built ArkLib.LongDecimal (15.5s)\n"
                "Built ArkLib.LeadingZero (01.5s)\n",
                encoding="utf-8")
            built = module_times.parse_logs([log])
            self.assertEqual(
                sorted(built),
                ["ArkLib.Long", "ArkLib.Ms", "ArkLib.OneDecimal",
                 "ArkLib.Ten"])
            self.assertEqual(built["ArkLib.Ms"]["seconds"], 0.25)
            self.assertEqual(built["ArkLib.Long"]["seconds"], 15.0)


if __name__ == "__main__":
    unittest.main()
