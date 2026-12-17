/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank6

/-! # The complete triangular rank estimate at rate 1/8

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.PinnedProfileEighth
open ThirdOrderAllWidthLists
open PinnedProfileEighthRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 286 284 674 = 12402816486 := by
  change sumTo row 95 = _
  have h0 : sumTo row 5 = 1572371298 := by
    simpa only [Nat.zero_add] using PinnedProfileEighthRank0.block
  have h1 : sumTo row 10 = 3010849059 :=
    append_block (b := 5) (y := 1438477761) h0 PinnedProfileEighthRank1.block
  have h2 : sumTo row 16 = 4568876076 :=
    append_block (b := 6) (y := 1558027017) h1 PinnedProfileEighthRank2.block
  have h3 : sumTo row 23 = 6169094136 :=
    append_block (b := 7) (y := 1600218060) h2 PinnedProfileEighthRank3.block
  have h4 : sumTo row 32 = 7912972998 :=
    append_block (b := 9) (y := 1743878862) h3 PinnedProfileEighthRank4.block
  have h5 : sumTo row 45 = 9874376266 :=
    append_block (b := 13) (y := 1961403268) h4 PinnedProfileEighthRank5.block
  have h6 : sumTo row 95 = 12402816486 :=
    append_block (b := 50) (y := 2528440220) h5 PinnedProfileEighthRank6.block
  exact h6

#print axioms block
end ProximityGap.PinnedProfileEighth
