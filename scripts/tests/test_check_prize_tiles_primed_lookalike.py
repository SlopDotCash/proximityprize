import importlib.util
from pathlib import Path
import sys
import unittest

TILES = Path(__file__).resolve().parents[1] / "integration" / "check_prize_tiles.py"
spec = importlib.util.spec_from_file_location("check_prize_tiles_primed", TILES)
tiles = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = tiles
spec.loader.exec_module(tiles)


class PrimedLookalikeTests(unittest.TestCase):
    def test_primed_definition_is_not_the_named_definition(self):
        # Lean identifiers may end in ' ! ?; symCount24000' is a different
        # definition from symCount24000 and must not be extracted for it.
        for suffix in ("'", "!", "?"):
            source = (f"def symCount24000{suffix} := 999\n"
                      "def symCount24000 := 24000\n")
            self.assertEqual(tiles.definition(source, "symCount24000"), "24000")

    def test_primed_lift_definition_is_not_the_named_definition(self):
        source = ("def g230BvpOutCost' := bjhLiftedCap ⟨1, 2, 3⟩ 999\n"
                  "def g230BvpOutCost := bjhLiftedCap ⟨1, 2, 3⟩ 7\n"
                  "def pureSingCostGen := bjhLiftedCap ⟨1, 2, 3⟩ 7 "
                  "bjhLiftedCap ⟨4, 5, 6⟩ 7\n")
        self.assertEqual(tiles.lift_scale(source), 7)


if __name__ == "__main__":
    unittest.main()
