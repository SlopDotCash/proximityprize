/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileQuarterRank4

/-! # The complete triangular rank estimate at rate 1/4

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.PinnedProfileQuarter
open ThirdOrderAllWidthLists
open PinnedProfileQuarterRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 307 248 546 = 10556865483 := by
  change sumTo row 83 = _
  have h0 : sumTo row 6 = 1781133115 := by
    simpa only [Nat.zero_add] using PinnedProfileQuarterRank0.block
  have h1 : sumTo row 14 = 3855904825 :=
    append_block (b := 8) (y := 2074771710) h0 PinnedProfileQuarterRank1.block
  have h2 : sumTo row 24 = 6008562469 :=
    append_block (b := 10) (y := 2152657644) h1 PinnedProfileQuarterRank2.block
  have h3 : sumTo row 40 = 8514916585 :=
    append_block (b := 16) (y := 2506354116) h2 PinnedProfileQuarterRank3.block
  have h4 : sumTo row 83 = 10556865483 :=
    append_block (b := 43) (y := 2041948898) h3 PinnedProfileQuarterRank4.block
  exact h4

#print axioms block
end ProximityGap.PinnedProfileQuarter
