import importlib.util
import tempfile
import unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "module_times", Path(__file__).resolve().parents[1] / "module_times.py"
)
module_times = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module_times)


class LatestModuleTimeTest(unittest.TestCase):
    def parse(self, *logs):
        with tempfile.TemporaryDirectory() as tmp:
            paths = []
            for index, log in enumerate(logs):
                path = Path(tmp) / f"log{index}.txt"
                path.write_text(log)
                paths.append(path)
            return module_times.parse_logs(paths)

    def test_later_log_replaces_earlier_sample(self):
        built = self.parse(
            "Built Fast in 1.0s\nBuilt Slow in 12s\n",
            "Built Fast in 4.2s\n",
        )
        self.assertEqual(built["Fast"], {"seconds": 4.2, "decimals": 1})
        self.assertEqual(built["Slow"], {"seconds": 12.0, "decimals": 0})

    def test_rebuild_within_one_log_keeps_last(self):
        built = self.parse("Built Fast in 1.0s\nBuilt Fast in 850ms\n")
        self.assertEqual(built["Fast"], {"seconds": 0.85, "decimals": 3})


if __name__ == "__main__":
    unittest.main()
