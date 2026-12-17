/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixQuarterRank9

/-! # Constant prefix of the layered rank estimate at rate 1/4

These blocks cover the constant part of a tapered support. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.TaperedPrefixQuarter
open ThirdOrderAllWidthLists
open TaperedPrefixQuarterRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 541 437 942 = 175467909207 := by
  change sumTo row 146 = _
  have h0 : sumTo row 7 = 20088033184 := by
    simpa only [Nat.zero_add] using TaperedPrefixQuarterRank0.block
  have h1 : sumTo row 15 = 41251451241 :=
    append_block (b := 8) (y := 21163418057) h0 TaperedPrefixQuarterRank1.block
  have h2 : sumTo row 24 = 62902272907 :=
    append_block (b := 9) (y := 21650821666) h1 TaperedPrefixQuarterRank2.block
  have h3 : sumTo row 35 = 86437308527 :=
    append_block (b := 11) (y := 23535035620) h2 TaperedPrefixQuarterRank3.block
  have h4 : sumTo row 48 = 110310313557 :=
    append_block (b := 13) (y := 23873005030) h3 TaperedPrefixQuarterRank4.block
  have h5 : sumTo row 65 = 135379741089 :=
    append_block (b := 17) (y := 25069427532) h4 TaperedPrefixQuarterRank5.block
  have h6 : sumTo row 87 = 157999266358 :=
    append_block (b := 22) (y := 22619525269) h5 TaperedPrefixQuarterRank6.block
  have h7 : sumTo row 109 = 170531618520 :=
    append_block (b := 22) (y := 12532352162) h6 TaperedPrefixQuarterRank7.block
  have h8 : sumTo row 131 = 175063645855 :=
    append_block (b := 22) (y := 4532027335) h7 TaperedPrefixQuarterRank8.block
  have h9 : sumTo row 146 = 175467909207 :=
    append_block (b := 15) (y := 404263352) h8 TaperedPrefixQuarterRank9.block
  exact h9

#print axioms block
end ProximityGap.TaperedPrefixQuarter
