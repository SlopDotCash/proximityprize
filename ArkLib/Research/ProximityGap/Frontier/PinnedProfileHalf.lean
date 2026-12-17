/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileHalfRank2

/-! # The complete triangular rank estimate at rate 1/2

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.PinnedProfileHalf
open ThirdOrderAllWidthLists
open PinnedProfileHalfRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 330 194 443 = 6910745930 := by
  change sumTo row 65 = _
  have h0 : sumTo row 12 = 2771179932 := by
    simpa only [Nat.zero_add] using PinnedProfileHalfRank0.block
  have h1 : sumTo row 37 = 6131938558 :=
    append_block (b := 25) (y := 3360758626) h0 PinnedProfileHalfRank1.block
  have h2 : sumTo row 65 = 6910745930 :=
    append_block (b := 28) (y := 778807372) h1 PinnedProfileHalfRank2.block
  exact h2

#print axioms block
end ProximityGap.PinnedProfileHalf
