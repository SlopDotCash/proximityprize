/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank14

/-! # The complete triangular rank estimate at rate 1/8

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.WeightedProfileEighth
open ThirdOrderAllWidthLists
open WeightedProfileEighthRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 525 521 1238 = 252531102164 := by
  change sumTo row 174 = _
  have h0 : sumTo row 5 = 17887898697 := by
    simpa only [Nat.zero_add] using WeightedProfileEighthRank0.block
  have h1 : sumTo row 10 = 34941075264 :=
    append_block (b := 5) (y := 17053176567) h0 WeightedProfileEighthRank1.block
  have h2 : sumTo row 16 = 54330946380 :=
    append_block (b := 6) (y := 19389871116) h1 WeightedProfileEighthRank2.block
  have h3 : sumTo row 22 = 72582404994 :=
    append_block (b := 6) (y := 18251458614) h2 WeightedProfileEighthRank3.block
  have h4 : sumTo row 29 = 92485571739 :=
    append_block (b := 7) (y := 19903166745) h3 WeightedProfileEighthRank4.block
  have h5 : sumTo row 36 = 110949780348 :=
    append_block (b := 7) (y := 18464208609) h4 WeightedProfileEighthRank5.block
  have h6 : sumTo row 44 = 130373699082 :=
    append_block (b := 8) (y := 19423918734) h5 WeightedProfileEighthRank6.block
  have h7 : sumTo row 53 = 150210057550 :=
    append_block (b := 9) (y := 19836358468) h6 WeightedProfileEighthRank7.block
  have h8 : sumTo row 64 = 171736729560 :=
    append_block (b := 11) (y := 21526672010) h7 WeightedProfileEighthRank8.block
  have h9 : sumTo row 77 = 193538322150 :=
    append_block (b := 13) (y := 21801592590) h8 WeightedProfileEighthRank9.block
  have h10 : sumTo row 94 = 216393155152 :=
    append_block (b := 17) (y := 22854833002) h9 WeightedProfileEighthRank10.block
  have h11 : sumTo row 116 = 236949752136 :=
    append_block (b := 22) (y := 20556596984) h10 WeightedProfileEighthRank11.block
  have h12 : sumTo row 138 = 248243137976 :=
    append_block (b := 22) (y := 11293385840) h11 WeightedProfileEighthRank12.block
  have h13 : sumTo row 160 = 252217211552 :=
    append_block (b := 22) (y := 3974073576) h12 WeightedProfileEighthRank13.block
  have h14 : sumTo row 174 = 252531102164 :=
    append_block (b := 14) (y := 313890612) h13 WeightedProfileEighthRank14.block
  exact h14

#print axioms block
end ProximityGap.WeightedProfileEighth
