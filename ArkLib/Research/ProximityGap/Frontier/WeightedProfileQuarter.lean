/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileQuarterRank9

/-! # The complete triangular rank estimate at rate 1/4

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.WeightedProfileQuarter
open ThirdOrderAllWidthLists
open WeightedProfileQuarterRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 537 433 958 = 168372793871 := by
  change sumTo row 145 = _
  have h0 : sumTo row 7 = 19444422396 := by
    simpa only [Nat.zero_add] using WeightedProfileQuarterRank0.block
  have h1 : sumTo row 15 = 39915494004 :=
    append_block (b := 8) (y := 20471071608) h0 WeightedProfileQuarterRank1.block
  have h2 : sumTo row 24 = 60840157283 :=
    append_block (b := 9) (y := 20924663279) h1 WeightedProfileQuarterRank2.block
  have h3 : sumTo row 35 = 83558703697 :=
    append_block (b := 11) (y := 22718546414) h2 WeightedProfileQuarterRank3.block
  have h4 : sumTo row 48 = 106561190661 :=
    append_block (b := 13) (y := 23002486964) h3 WeightedProfileQuarterRank4.block
  have h5 : sumTo row 65 = 130638203799 :=
    append_block (b := 17) (y := 24077013138) h4 WeightedProfileQuarterRank5.block
  have h6 : sumTo row 87 = 152213015904 :=
    append_block (b := 22) (y := 21574812105) h5 WeightedProfileQuarterRank6.block
  have h7 : sumTo row 109 = 163981642070 :=
    append_block (b := 22) (y := 11768626166) h6 WeightedProfileQuarterRank7.block
  have h8 : sumTo row 131 = 168065025473 :=
    append_block (b := 22) (y := 4083383403) h7 WeightedProfileQuarterRank8.block
  have h9 : sumTo row 145 = 168372793871 :=
    append_block (b := 14) (y := 307768398) h8 WeightedProfileQuarterRank9.block
  exact h9

#print axioms block
end ProximityGap.WeightedProfileQuarter
