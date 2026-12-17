import importlib.util
from pathlib import Path
import sys
import unittest

TILES = Path(__file__).resolve().parents[1] / "integration" / "check_prize_tiles.py"
spec = importlib.util.spec_from_file_location("check_prize_tiles_commented", TILES)
tiles = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = tiles
spec.loader.exec_module(tiles)


class CommentedDefinitionTests(unittest.TestCase):
    def test_block_comment_definition_is_ignored(self):
        source = ("/-\ndef symCount24000 := 999\n-/\n"
                  "def symCount24000 := 24000\n")
        self.assertEqual(tiles.definition(source, "symCount24000"), "24000")

    def test_string_definition_is_ignored(self):
        source = ('def note := "\ndef symCount24000 := 999\n"\n'
                   "def symCount24000 := 24000\n")
        self.assertEqual(tiles.definition(source, "symCount24000"), "24000")

    def test_commented_lift_scale_is_ignored(self):
        source = ("/-\ndef g230BvpOutCost := bjhLiftedCap ⟨1, 2, 3⟩ 999\n-/\n"
                  "def g230BvpOutCost := bjhLiftedCap ⟨1, 2, 3⟩ 7\n"
                  "def pureSingCostGen := bjhLiftedCap ⟨1, 2, 3⟩ 7 "
                  "bjhLiftedCap ⟨4, 5, 6⟩ 7\n")
        self.assertEqual(tiles.lift_scale(source), 7)


if __name__ == "__main__":
    unittest.main()
