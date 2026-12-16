"""syz18_pairjoint_self_exclusion must anchor its results file to the script directory."""
import importlib.util
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/probes/probe_syz18_pairjoint_self_exclusion.py"


class Syz18PairjointSelfExclusionResultsPathTests(unittest.TestCase):
    def test_results_path_anchored(self):
        spec = importlib.util.spec_from_file_location("probe_under_test", SCRIPT)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        self.assertTrue(module.RESULTS_PATH.is_absolute())
        self.assertEqual(module.RESULTS_PATH, ROOT / "scripts/probes/syz18_results.json")


if __name__ == "__main__":
    unittest.main()
