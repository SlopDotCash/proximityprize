/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileHalfRank6

/-! # The complete triangular rank estimate at rate 1/2

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.WeightedProfileHalf
open ThirdOrderAllWidthLists
open WeightedProfileHalfRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 592 348 796 = 125042302824 := by
  change sumTo row 117 = _
  have h0 : sumTo row 12 = 29946185817 := by
    simpa only [Nat.zero_add] using WeightedProfileHalfRank0.block
  have h1 : sumTo row 27 = 61061591017 :=
    append_block (b := 15) (y := 31115405200) h0 WeightedProfileHalfRank1.block
  have h2 : sumTo row 47 = 92048767669 :=
    append_block (b := 20) (y := 30987176652) h1 WeightedProfileHalfRank2.block
  have h3 : sumTo row 69 = 113230115131 :=
    append_block (b := 22) (y := 21181347462) h2 WeightedProfileHalfRank3.block
  have h4 : sumTo row 91 = 122944777173 :=
    append_block (b := 22) (y := 9714662042) h3 WeightedProfileHalfRank4.block
  have h5 : sumTo row 113 = 125033130880 :=
    append_block (b := 22) (y := 2088353707) h4 WeightedProfileHalfRank5.block
  have h6 : sumTo row 117 = 125042302824 :=
    append_block (b := 4) (y := 9171944) h5 WeightedProfileHalfRank6.block
  exact h6

#print axioms block
end ProximityGap.WeightedProfileHalf
