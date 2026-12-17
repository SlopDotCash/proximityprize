/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank22

/-! # The complete triangular rank estimate at rate 1/16

Each block certifies its contiguous range of highest-jet exponents. Adding
the disjoint ranges computes a rank upper bound even if some of the local
constraints are dependent.
-/
namespace ProximityGap.WeightedProfileSixteenth
open ThirdOrderAllWidthLists
open WeightedProfileSixteenthRank0 (row)

private theorem append_block {a b x y : ℕ}
    (prior : sumTo row a = x) (next : sumTo (fun i => row (a + i)) b = y) :
    sumTo row (a + b) = x + y := by
  rw [← prior, ← next]
  simp only [sumTo_eq, Finset.sum_range_add]

/-- The triangular local-rank bound for this interpolation profile. -/
theorem block : TriangularThree.fast 521 625 1631 = 393788836846 := by
  change sumTo row 209 = _
  have h0 : sumTo row 4 = 19107436907 := by
    simpa only [Nat.zero_add] using WeightedProfileSixteenthRank0.block
  have h1 : sumTo row 8 = 37601694778 :=
    append_block (b := 4) (y := 18494257871) h0 WeightedProfileSixteenthRank1.block
  have h2 : sumTo row 12 = 55492620621 :=
    append_block (b := 4) (y := 17890925843) h1 WeightedProfileSixteenthRank2.block
  have h3 : sumTo row 16 = 72790061444 :=
    append_block (b := 4) (y := 17297440823) h2 WeightedProfileSixteenthRank3.block
  have h4 : sumTo row 20 = 89503864255 :=
    append_block (b := 4) (y := 16713802811) h3 WeightedProfileSixteenthRank4.block
  have h5 : sumTo row 24 = 105643876062 :=
    append_block (b := 4) (y := 16140011807) h4 WeightedProfileSixteenthRank5.block
  have h6 : sumTo row 28 = 121219943873 :=
    append_block (b := 4) (y := 15576067811) h5 WeightedProfileSixteenthRank6.block
  have h7 : sumTo row 33 = 139911975146 :=
    append_block (b := 5) (y := 18692031273) h6 WeightedProfileSixteenthRank7.block
  have h8 : sumTo row 38 = 157757479486 :=
    append_block (b := 5) (y := 17845504340) h7 WeightedProfileSixteenthRank8.block
  have h9 : sumTo row 43 = 174775669492 :=
    append_block (b := 5) (y := 17018190006) h8 WeightedProfileSixteenthRank9.block
  have h10 : sumTo row 49 = 194132758192 :=
    append_block (b := 6) (y := 19357088700) h9 WeightedProfileSixteenthRank10.block
  have h11 : sumTo row 55 = 212360499991 :=
    append_block (b := 6) (y := 18227741799) h10 WeightedProfileSixteenthRank11.block
  have h12 : sumTo row 62 = 232245815950 :=
    append_block (b := 7) (y := 19885315959) h11 WeightedProfileSixteenthRank12.block
  have h13 : sumTo row 69 = 250700428415 :=
    append_block (b := 7) (y := 18454612465) h12 WeightedProfileSixteenthRank13.block
  have h14 : sumTo row 77 = 270119939091 :=
    append_block (b := 8) (y := 19419510676) h13 WeightedProfileSixteenthRank14.block
  have h15 : sumTo row 86 = 289956474296 :=
    append_block (b := 9) (y := 19836535205) h14 WeightedProfileSixteenthRank15.block
  have h16 : sumTo row 97 = 311500024198 :=
    append_block (b := 11) (y := 21543549902) h15 WeightedProfileSixteenthRank16.block
  have h17 : sumTo row 110 = 333361731006 :=
    append_block (b := 13) (y := 21861706808) h16 WeightedProfileSixteenthRank17.block
  have h18 : sumTo row 127 = 356378848875 :=
    append_block (b := 17) (y := 23017117869) h17 WeightedProfileSixteenthRank18.block
  have h19 : sumTo row 149 = 377284006137 :=
    append_block (b := 22) (y := 20905157262) h18 WeightedProfileSixteenthRank19.block
  have h20 : sumTo row 171 = 389015376216 :=
    append_block (b := 22) (y := 11731370079) h19 WeightedProfileSixteenthRank20.block
  have h21 : sumTo row 193 = 393367139126 :=
    append_block (b := 22) (y := 4351762910) h20 WeightedProfileSixteenthRank21.block
  have h22 : sumTo row 209 = 393788836846 :=
    append_block (b := 16) (y := 421697720) h21 WeightedProfileSixteenthRank22.block
  exact h22

#print axioms block
end ProximityGap.WeightedProfileSixteenth
