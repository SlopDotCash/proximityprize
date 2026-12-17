"""Regression tests for the independent p30R3 integer replay."""

import contextlib
import io
import json
import math
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import check_prize_tiles as tiles

SYMBOLS = 1911342284634230
FIRST = (36, 43, 3, 4, 1, 1, 1, 57)
PRICE = 1658000000000
BVP = (
    "def bvpTerm (c0 c1 c2 c3 c4 : BJHCap) (w : ℕ) : ℕ :=\n"
    "  cdivNat (82482 * bjhMixFast c0 c1 c2 c3 c4 + 46221 * bjhMixFast c0 c1 c2 c3 (4, 4, 1)) "
    "(13824 * w * 46221)"
)


class TileArithmeticTests(unittest.TestCase):
    def test_split_table_checks_reference_and_last_shape_band(self):
        source = """private def p30R3NgTiles_part0 : List Pr0Tile := [
  ⟨24, 45, 3, 8, 1, 2⟩,
  ⟨4, 32, 9, 11, 1, 3⟩,
  ⟨4, 18, 12, 13, 1, 4⟩]
def p30R3NgTiles : List Pr0Tile :=
  p30R3NgTiles_part0
def checkP30R3NgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)
"""
        rows, multiplier = tiles.parse_table(source, "Ng")
        self.assertEqual((len(rows), multiplier), (3, 1273000000000))
        with self.assertRaises(ValueError):
            tiles.parse_table(source.replace("  p30R3NgTiles_part0", "  []"), "Ng")
        self.assertIn((5, 14, 4), tiles.required_shapes([0] * 14 + [5], {}))

    def test_bvp_formula_refuses_inconsistent_weights_or_denominator(self):
        self.assertEqual(tiles.bvp_weights(BVP), (82482, 46221))
        malformed = (
            BVP.replace("46221", "46230", 1),
            BVP.replace("46221", "0"),
            BVP.replace("13824", "13825"),
            BVP.replace("(4, 4, 1)", "(4, 4, 0)"),
        )
        for text in malformed:
            with self.subTest(text=text), self.assertRaisesRegex(ValueError, "bvpTerm"):
                tiles.bvp_weights(text)

    def test_closed_box_bound_matches_direct_sums(self):
        for b in range(10):
            for j in range(24):
                for t in (0, 1, 4, 10):
                    top = min(t, b, j // 3)
                    split = (max(j - b, 0) + 1) // 2
                    first = sum(
                        math.comb(b - x + 3, 3) for x in range(min(top + 1, split))
                    )
                    second = sum(
                        (2 * b - j + 2 + x) * (j + 2 - 3 * x) ** 2
                        for x in range(split, top + 1)
                    )
                    expected = first + max(0, (second + 7) // 8)
                    self.assertEqual(tiles.box_bound(b, j, t), expected, (b, j, t))

    def test_repeated_caps_have_distinct_indices(self):
        cap = (7, 5, 1)
        self.assertEqual(tiles.mixed_volume(*([cap] * 5)), 120 * tiles.volume(*cap))

    def test_known_failure_changes_with_layer_need(self):
        rejected = tiles.check_tile(FIRST, 699449443392357312, SYMBOLS, PRICE)
        self.assertEqual(rejected["layer_lhs"], 723849042392259924)
        self.assertFalse(rejected["layer_ok"])
        self.assertTrue(rejected["cost_ok"])
        self.assertEqual(rejected["cost"], 54887936661819)
        revised = tiles.check_tile(FIRST, 724709925348046239, SYMBOLS, PRICE)
        self.assertTrue(revised["layer_ok"])
        self.assertEqual(revised["layer_margin"], 860882955786315)
        self.assertEqual(rejected["cost"], revised["cost"])

    def test_strict_layer_but_inclusive_cost(self):
        with patch.object(tiles, "tile_cost", return_value=57 * PRICE):
            at = tiles.check_tile(FIRST, 723849042392259924, SYMBOLS, PRICE)
            above = tiles.check_tile(FIRST, 723849042392259925, SYMBOLS, PRICE)
            self.assertTrue(at["cost_ok"])
            self.assertFalse(at["layer_ok"])
            self.assertTrue(above["layer_ok"])

    def test_shortened_length_changes_both_cost_and_layer(self):
        revised = tiles.check_tile(
            (*FIRST[:-1], 44), 699509680325258762, SYMBOLS, 2200000000000
        )
        self.assertEqual(revised["layer_lhs"], 699001592692014934)
        self.assertEqual(revised["cost"], 71278203684279)
        self.assertTrue(revised["layer_ok"] and revised["cost_ok"])

    def test_unsupported_np_branch_is_rejected(self):
        table = "def p30R3NpTiles : List P8k60Tile := [\n  ⟨36,43,3,4,1,1,0,57⟩\n]"
        with self.assertRaisesRegex(ValueError, "Unsupported tile branch"):
            tiles.parse_table(table, "Np")


LIFTS = """def g230BvpOutCost :=
  let c4B := bjhLiftedCap ⟨pb, pj, pt⟩ 133437
def pureSingCostGen :=
  let c4_s1 := bjhLiftedCap ⟨b, j, t⟩ 133437
  let c4_s2 := bjhLiftedCap ⟨b, j, 1⟩ 133437
"""


class TileReplayTests(unittest.TestCase):
    def test_changed_lift_scale(self):
        self.assertEqual(tiles.tile_cost(45, 8, 2, 1, (82531, 46173), 133444), 54555058165026)
        self.assertEqual(tiles.lift_scale(LIFTS.replace("133437", "133455")), 133455)
        with self.assertRaisesRegex(ValueError, "Inconsistent"):
            tiles.lift_scale(LIFTS.replace("133437", "133455", 1))

    def test_ng_replacement_skips_layers_and_covers_every_shape(self):
        source = {
            "Subcase2bBudgets": BVP,
            "Subcase2bAncillaryDefs": LIFTS,
            "PrimaryRow4_24000": f"abbrev symCount24000 : ℕ := {SYMBOLS}",
            "PrimaryRow4_24000_6976": "abbrev layerNeed24000_6976 : ℕ := 699449443392357312",
            "Subcase2bPers24BDefs": "def maxPersistentB24B : ℕ → ℕ\n"
            + "".join(
                f"  | {j} => {m}\n"
                for j, m in enumerate((38, 35, 32, 29, 26, 23, 18, 11), 3)
            )
            + "  | _ => 0\n",
            "Subcase2bAncillaryDefsD": """def p8k30MaxBList : List ℕ := [0,0,0,43,41,39,37,35,32,29,25,20,13,5]
def checkP30R3NgTile (T : Pr0Tile) : Bool :=
  let w0 := T.b0 + 7 * T.j0
  decide (g230BvpOutCost T.b1 T.j1 T.t1 (308, 129, 0) 1 (32160, 13920, 0) 2 (32160, 13920, 0) 2 ≤ 1273000000000 * w0)
def p30R3NgTiles : List Pr0Tile := [
  ⟨24, 43, 3, 8, 1, 2⟩,
  ⟨4, 29, 9, 13, 1, 4⟩
]
""",
        }
        output = io.StringIO()
        with (
            patch.object(
                tiles, "read_source", side_effect=lambda repo, pr, name: source[name]
            ),
            contextlib.redirect_stdout(output),
        ):
            self.assertEqual(tiles.main(["ignored", "--pr", "770", "--json"]), 0)
            (report,) = json.loads(output.getvalue())
            self.assertTrue(report["passed"])
            self.assertEqual(report["shape_count"], 232)
            self.assertEqual(
                [r["cost"] for r in report["tiles"]], [52425533650582, 82500435394656]
            )
            self.assertTrue(all(r["layer_lhs"] is None for r in report["tiles"]))
            for pr, base, scale, costs in [
                (777, 82501, 46230, [52427388259121, 82503359389458]),
                (778, 82492, 46231, [52420583848535, 82492631486095]),
            ]:
                with self.subTest(pr=pr):
                    source["Subcase2bBudgets"] = BVP.replace("82482", str(base)).replace(
                        "46221", str(scale)
                    )
                    report = tiles.replay(Path("ignored"), pr)
                    self.assertEqual(report["bvp_weights"], (base, scale))
                    self.assertEqual([r["cost"] for r in report["tiles"]], costs)
                    self.assertTrue(report["passed"])
            source["Subcase2bBudgets"] = BVP
            name = "Subcase2bAncillaryDefsD"
            source[name] = source[name].replace("24, 43", "24, 42")
            self.assertEqual(tiles.main(["ignored", "--pr", "770"]), 1)

    def test_ref_arguments_are_rejected_before_reading(self):
        with (
            patch.object(tiles, "read_source") as read,
            contextlib.redirect_stderr(io.StringIO()),
        ):
            for arg in ("HEAD", "--help-ref", "772", "769:another/file"):
                with self.subTest(arg=arg), self.assertRaises(SystemExit) as err:
                    tiles.main(["ignored", "--pr", arg])
                self.assertEqual(err.exception.code, 2)
            read.assert_not_called()

    def test_missing_objects_are_reported_without_a_traceback(self):
        errors = io.StringIO()
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stderr(errors):
            self.assertEqual(tiles.main([tmp, "--pr", "769"]), 1)
        self.assertIn(tiles.HEADS[769], errors.getvalue())
        self.assertNotIn("Traceback", errors.getvalue())


if __name__ == "__main__":
    unittest.main()
