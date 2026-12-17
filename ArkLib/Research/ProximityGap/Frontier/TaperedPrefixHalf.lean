/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaperedPrefixHalfRank6

/-! # Constant prefix of the layered rank estimate at rate 1/2

These blocks cover the constant part of a tapered support. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.TaperedPrefixHalf
open ThirdOrderAllWidthLists
open TaperedPrefixHalfRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 598 353 774 = 132722749695 := by
  change sumTo row 118 = _
  have h0 : sumTo row 11 = 28900089246 := by
    simpa only [Nat.zero_add] using TaperedPrefixHalfRank0.block
  have h1 : sumTo row 25 = 60060735665 :=
    append_block (b := 14) (y := 31160646419) h0 TaperedPrefixHalfRank1.block
  have h2 : sumTo row 44 = 92614553075 :=
    append_block (b := 19) (y := 32553817410) h1 TaperedPrefixHalfRank2.block
  have h3 : sumTo row 66 = 117119989899 :=
    append_block (b := 22) (y := 24505436824) h2 TaperedPrefixHalfRank3.block
  have h4 : sumTo row 88 = 129291241508 :=
    append_block (b := 22) (y := 12171251609) h3 TaperedPrefixHalfRank4.block
  have h5 : sumTo row 110 = 132633906537 :=
    append_block (b := 22) (y := 3342665029) h4 TaperedPrefixHalfRank5.block
  have h6 : sumTo row 118 = 132722749695 :=
    append_block (b := 8) (y := 88843158) h5 TaperedPrefixHalfRank6.block
  exact h6

#print axioms block
end ProximityGap.TaperedPrefixHalf
