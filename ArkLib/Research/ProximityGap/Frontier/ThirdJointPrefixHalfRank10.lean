/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 34..38 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank10
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_34_0 : block 598 353 152 775 34 0 16 = 337383035 := by decide +kernel
private theorem b_34_1 : block 598 353 152 775 34 16 32 = 310712208 := by decide +kernel
private theorem b_34_2 : block 598 353 152 775 34 32 48 = 281829533 := by decide +kernel
private theorem b_34_3 : block 598 353 152 775 34 48 64 = 250868359 := by decide +kernel
private theorem b_34_4 : block 598 353 152 775 34 64 80 = 216186351 := by decide +kernel
private theorem b_34_5 : block 598 353 152 775 34 80 96 = 170776481 := by decide +kernel
private theorem b_34_6 : block 598 353 152 775 34 96 112 = 111569471 := by decide +kernel
private theorem b_34_7 : block 598 353 152 775 34 112 119 = 26133933 := by decide +kernel
private theorem row_34 : row 598 353 152 775 34 = 1705459371 := by
  rw [row_eq_block 598 353 152 775 34]
  have h0 : block 598 353 152 775 34 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 34 0 16 = 337383035 := advance (by decide) h0 b_34_0
  have h2 : block 598 353 152 775 34 0 32 = 648095243 := advance (by decide) h1 b_34_1
  have h3 : block 598 353 152 775 34 0 48 = 929924776 := advance (by decide) h2 b_34_2
  have h4 : block 598 353 152 775 34 0 64 = 1180793135 := advance (by decide) h3 b_34_3
  have h5 : block 598 353 152 775 34 0 80 = 1396979486 := advance (by decide) h4 b_34_4
  have h6 : block 598 353 152 775 34 0 96 = 1567755967 := advance (by decide) h5 b_34_5
  have h7 : block 598 353 152 775 34 0 112 = 1679325438 := advance (by decide) h6 b_34_6
  have h8 : block 598 353 152 775 34 0 119 = 1705459371 := advance (by decide) h7 b_34_7
  exact h8
private theorem b_35_0 : block 598 353 152 775 35 0 16 = 335939581 := by decide +kernel
private theorem b_35_1 : block 598 353 152 775 35 16 32 = 308831762 := by decide +kernel
private theorem b_35_2 : block 598 353 152 775 35 32 48 = 279459529 := by decide +kernel
private theorem b_35_3 : block 598 353 152 775 35 48 64 = 247941876 := by decide +kernel
private theorem b_35_4 : block 598 353 152 775 35 64 80 = 212354351 := by decide +kernel
private theorem b_35_5 : block 598 353 152 775 35 80 96 = 165738465 := by decide +kernel
private theorem b_35_6 : block 598 353 152 775 35 96 112 = 105098111 := by decide +kernel
private theorem b_35_7 : block 598 353 152 775 35 112 118 = 20496105 := by decide +kernel
private theorem row_35 : row 598 353 152 775 35 = 1675859780 := by
  rw [row_eq_block 598 353 152 775 35]
  have h0 : block 598 353 152 775 35 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 35 0 16 = 335939581 := advance (by decide) h0 b_35_0
  have h2 : block 598 353 152 775 35 0 32 = 644771343 := advance (by decide) h1 b_35_1
  have h3 : block 598 353 152 775 35 0 48 = 924230872 := advance (by decide) h2 b_35_2
  have h4 : block 598 353 152 775 35 0 64 = 1172172748 := advance (by decide) h3 b_35_3
  have h5 : block 598 353 152 775 35 0 80 = 1384527099 := advance (by decide) h4 b_35_4
  have h6 : block 598 353 152 775 35 0 96 = 1550265564 := advance (by decide) h5 b_35_5
  have h7 : block 598 353 152 775 35 0 112 = 1655363675 := advance (by decide) h6 b_35_6
  have h8 : block 598 353 152 775 35 0 118 = 1675859780 := advance (by decide) h7 b_35_7
  exact h8
private theorem b_36_0 : block 598 353 152 775 36 0 16 = 334457391 := by decide +kernel
private theorem b_36_1 : block 598 353 152 775 36 16 32 = 306902596 := by decide +kernel
private theorem b_36_2 : block 598 353 152 775 36 32 48 = 277030821 := by decide +kernel
private theorem b_36_3 : block 598 353 152 775 36 48 64 = 244942845 := by decide +kernel
private theorem b_36_4 : block 598 353 152 775 36 64 80 = 208424607 := by decide +kernel
private theorem b_36_5 : block 598 353 152 775 36 80 96 = 160582481 := by decide +kernel
private theorem b_36_6 : block 598 353 152 775 36 96 112 = 98488555 := by decide +kernel
private theorem b_36_7 : block 598 353 152 775 36 112 117 = 15471795 := by decide +kernel
private theorem row_36 : row 598 353 152 775 36 = 1646301091 := by
  rw [row_eq_block 598 353 152 775 36]
  have h0 : block 598 353 152 775 36 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 36 0 16 = 334457391 := advance (by decide) h0 b_36_0
  have h2 : block 598 353 152 775 36 0 32 = 641359987 := advance (by decide) h1 b_36_1
  have h3 : block 598 353 152 775 36 0 48 = 918390808 := advance (by decide) h2 b_36_2
  have h4 : block 598 353 152 775 36 0 64 = 1163333653 := advance (by decide) h3 b_36_3
  have h5 : block 598 353 152 775 36 0 80 = 1371758260 := advance (by decide) h4 b_36_4
  have h6 : block 598 353 152 775 36 0 96 = 1532340741 := advance (by decide) h5 b_36_5
  have h7 : block 598 353 152 775 36 0 112 = 1630829296 := advance (by decide) h6 b_36_6
  have h8 : block 598 353 152 775 36 0 117 = 1646301091 := advance (by decide) h7 b_36_7
  exact h8
private theorem b_37_0 : block 598 353 152 775 37 0 16 = 332935153 := by decide +kernel
private theorem b_37_1 : block 598 353 152 775 37 16 32 = 304923398 := by decide +kernel
private theorem b_37_2 : block 598 353 152 775 37 32 48 = 274542097 := by decide +kernel
private theorem b_37_3 : block 598 353 152 775 37 48 64 = 241869469 := by decide +kernel
private theorem b_37_4 : block 598 353 152 775 37 64 80 = 204395359 := by decide +kernel
private theorem b_37_5 : block 598 353 152 775 37 80 96 = 155306769 := by decide +kernel
private theorem b_37_6 : block 598 353 152 775 37 96 112 = 91739035 := by decide +kernel
private theorem b_37_7 : block 598 353 152 775 37 112 116 = 11073620 := by decide +kernel
private theorem row_37 : row 598 353 152 775 37 = 1616784900 := by
  rw [row_eq_block 598 353 152 775 37]
  have h0 : block 598 353 152 775 37 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 37 0 16 = 332935153 := advance (by decide) h0 b_37_0
  have h2 : block 598 353 152 775 37 0 32 = 637858551 := advance (by decide) h1 b_37_1
  have h3 : block 598 353 152 775 37 0 48 = 912400648 := advance (by decide) h2 b_37_2
  have h4 : block 598 353 152 775 37 0 64 = 1154270117 := advance (by decide) h3 b_37_3
  have h5 : block 598 353 152 775 37 0 80 = 1358665476 := advance (by decide) h4 b_37_4
  have h6 : block 598 353 152 775 37 0 96 = 1513972245 := advance (by decide) h5 b_37_5
  have h7 : block 598 353 152 775 37 0 112 = 1605711280 := advance (by decide) h6 b_37_6
  have h8 : block 598 353 152 775 37 0 116 = 1616784900 := advance (by decide) h7 b_37_7
  exact h8
private theorem b_38_0 : block 598 353 152 775 38 0 16 = 331371555 := by decide +kernel
private theorem b_38_1 : block 598 353 152 775 38 16 32 = 302892856 := by decide +kernel
private theorem b_38_2 : block 598 353 152 775 38 32 48 = 271992045 := by decide +kernel
private theorem b_38_3 : block 598 353 152 775 38 48 64 = 238719933 := by decide +kernel
private theorem b_38_4 : block 598 353 152 775 38 64 80 = 200264847 := by decide +kernel
private theorem b_38_5 : block 598 353 152 775 38 80 96 = 149909569 := by decide +kernel
private theorem b_38_6 : block 598 353 152 775 38 96 112 = 84847779 := by decide +kernel
private theorem b_38_7 : block 598 353 152 775 38 112 115 = 7314351 := by decide +kernel
private theorem row_38 : row 598 353 152 775 38 = 1587312935 := by
  rw [row_eq_block 598 353 152 775 38]
  have h0 : block 598 353 152 775 38 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 38 0 16 = 331371555 := advance (by decide) h0 b_38_0
  have h2 : block 598 353 152 775 38 0 32 = 634264411 := advance (by decide) h1 b_38_1
  have h3 : block 598 353 152 775 38 0 48 = 906256456 := advance (by decide) h2 b_38_2
  have h4 : block 598 353 152 775 38 0 64 = 1144976389 := advance (by decide) h3 b_38_3
  have h5 : block 598 353 152 775 38 0 80 = 1345241236 := advance (by decide) h4 b_38_4
  have h6 : block 598 353 152 775 38 0 96 = 1495150805 := advance (by decide) h5 b_38_5
  have h7 : block 598 353 152 775 38 0 112 = 1579998584 := advance (by decide) h6 b_38_6
  have h8 : block 598 353 152 775 38 0 115 = 1587312935 := advance (by decide) h7 b_38_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (34 + r)) 5 = 8231718077 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (34 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (34 + r)) 1 = 1705459371 := advanceRow h0 row_34
  have h2 : sumTo (fun r => row 598 353 152 775 (34 + r)) 2 = 3381319151 := advanceRow h1 row_35
  have h3 : sumTo (fun r => row 598 353 152 775 (34 + r)) 3 = 5027620242 := advanceRow h2 row_36
  have h4 : sumTo (fun r => row 598 353 152 775 (34 + r)) 4 = 6644405142 := advanceRow h3 row_37
  have h5 : sumTo (fun r => row 598 353 152 775 (34 + r)) 5 = 8231718077 := advanceRow h4 row_38
  exact h5

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank10
