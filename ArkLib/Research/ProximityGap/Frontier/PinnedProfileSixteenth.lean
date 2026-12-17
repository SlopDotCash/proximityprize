/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank10

/-! # The complete triangular rank estimate at rate 1/16

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.PinnedProfileSixteenth
open ThirdOrderAllWidthLists
open PinnedProfileSixteenthRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 267 321 834 = 14314425803 := by
  change sumTo row 108 = _
  have h0 : sumTo row 3 = 1001973317 := by
    simpa only [Nat.zero_add] using PinnedProfileSixteenthRank0.block
  have h1 : sumTo row 7 = 2265430306 :=
    append_block (b := 4) (y := 1263456989) h0 PinnedProfileSixteenthRank1.block
  have h2 : sumTo row 11 = 3448406091 :=
    append_block (b := 4) (y := 1182975785) h1 PinnedProfileSixteenthRank2.block
  have h3 : sumTo row 15 = 4553505632 :=
    append_block (b := 4) (y := 1105099541) h2 PinnedProfileSixteenthRank3.block
  have h4 : sumTo row 20 = 5829337347 :=
    append_block (b := 5) (y := 1275831715) h3 PinnedProfileSixteenthRank4.block
  have h5 : sumTo row 26 = 7212261030 :=
    append_block (b := 6) (y := 1382923683) h4 PinnedProfileSixteenthRank5.block
  have h6 : sumTo row 33 = 8632902859 :=
    append_block (b := 7) (y := 1420641829) h5 PinnedProfileSixteenthRank6.block
  have h7 : sumTo row 41 = 10021235467 :=
    append_block (b := 8) (y := 1388332608) h6 PinnedProfileSixteenthRank7.block
  have h8 : sumTo row 52 = 11565381295 :=
    append_block (b := 11) (y := 1544145828) h7 PinnedProfileSixteenthRank8.block
  have h9 : sumTo row 72 = 13427926358 :=
    append_block (b := 20) (y := 1862545063) h8 PinnedProfileSixteenthRank9.block
  have h10 : sumTo row 108 = 14314425803 :=
    append_block (b := 36) (y := 886499445) h9 PinnedProfileSixteenthRank10.block
  exact h10

#print axioms block
end ProximityGap.PinnedProfileSixteenth
