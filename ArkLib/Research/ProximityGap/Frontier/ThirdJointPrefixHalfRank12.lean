/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 45..52 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank12
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_45_0 : block 598 353 152 775 45 0 16 = 319158081 := by decide +kernel
private theorem b_45_1 : block 598 353 152 775 45 16 32 = 287131222 := by decide +kernel
private theorem b_45_2 : block 598 353 152 775 45 32 48 = 252314289 := by decide +kernel
private theorem b_45_3 : block 598 353 152 775 45 48 64 = 214384461 := by decide +kernel
private theorem b_45_4 : block 598 353 152 775 45 64 80 = 168368031 := by decide +kernel
private theorem b_45_5 : block 598 353 152 775 45 80 96 = 108579645 := by decide +kernel
private theorem b_45_6 : block 598 353 152 775 45 96 108 = 32484651 := by decide +kernel
private theorem row_45 : row 598 353 152 775 45 = 1382420380 := by
  rw [row_eq_block 598 353 152 775 45]
  have h0 : block 598 353 152 775 45 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 45 0 16 = 319158081 := advance (by decide) h0 b_45_0
  have h2 : block 598 353 152 775 45 0 32 = 606289303 := advance (by decide) h1 b_45_1
  have h3 : block 598 353 152 775 45 0 48 = 858603592 := advance (by decide) h2 b_45_2
  have h4 : block 598 353 152 775 45 0 64 = 1072988053 := advance (by decide) h3 b_45_3
  have h5 : block 598 353 152 775 45 0 80 = 1241356084 := advance (by decide) h4 b_45_4
  have h6 : block 598 353 152 775 45 0 96 = 1349935729 := advance (by decide) h5 b_45_5
  have h7 : block 598 353 152 775 45 0 108 = 1382420380 := advance (by decide) h6 b_45_6
  exact h7
private theorem b_46_0 : block 598 353 152 775 46 0 16 = 317216371 := by decide +kernel
private theorem b_46_1 : block 598 353 152 775 46 16 32 = 284642696 := by decide +kernel
private theorem b_46_2 : block 598 353 152 775 46 32 48 = 249226381 := by decide +kernel
private theorem b_46_3 : block 598 353 152 775 46 48 64 = 210558145 := by decide +kernel
private theorem b_46_4 : block 598 353 152 775 46 64 80 = 163364047 := by decide +kernel
private theorem b_46_5 : block 598 353 152 775 46 80 96 = 102147141 := by decide +kernel
private theorem b_46_6 : block 598 353 152 775 46 96 107 = 26225490 := by decide +kernel
private theorem row_46 : row 598 353 152 775 46 = 1353380271 := by
  rw [row_eq_block 598 353 152 775 46]
  have h0 : block 598 353 152 775 46 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 46 0 16 = 317216371 := advance (by decide) h0 b_46_0
  have h2 : block 598 353 152 775 46 0 32 = 601859067 := advance (by decide) h1 b_46_1
  have h3 : block 598 353 152 775 46 0 48 = 851085448 := advance (by decide) h2 b_46_2
  have h4 : block 598 353 152 775 46 0 64 = 1061643593 := advance (by decide) h3 b_46_3
  have h5 : block 598 353 152 775 46 0 80 = 1225007640 := advance (by decide) h4 b_46_4
  have h6 : block 598 353 152 775 46 0 96 = 1327154781 := advance (by decide) h5 b_46_5
  have h7 : block 598 353 152 775 46 0 107 = 1353380271 := advance (by decide) h6 b_46_6
  exact h7
private theorem b_47_0 : block 598 353 152 775 47 0 16 = 315221493 := by decide +kernel
private theorem b_47_1 : block 598 353 152 775 47 16 32 = 282091018 := by decide +kernel
private theorem b_47_2 : block 598 353 152 775 47 32 48 = 246065337 := by decide +kernel
private theorem b_47_3 : block 598 353 152 775 47 48 64 = 206638524 := by decide +kernel
private theorem b_47_4 : block 598 353 152 775 47 64 80 = 158242959 := by decide +kernel
private theorem b_47_5 : block 598 353 152 775 47 80 96 = 95577269 := by decide +kernel
private theorem b_47_6 : block 598 353 152 775 47 96 106 = 20569280 := by decide +kernel
private theorem row_47 : row 598 353 152 775 47 = 1324405880 := by
  rw [row_eq_block 598 353 152 775 47]
  have h0 : block 598 353 152 775 47 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 47 0 16 = 315221493 := advance (by decide) h0 b_47_0
  have h2 : block 598 353 152 775 47 0 32 = 597312511 := advance (by decide) h1 b_47_1
  have h3 : block 598 353 152 775 47 0 48 = 843377848 := advance (by decide) h2 b_47_2
  have h4 : block 598 353 152 775 47 0 64 = 1050016372 := advance (by decide) h3 b_47_3
  have h5 : block 598 353 152 775 47 0 80 = 1208259331 := advance (by decide) h4 b_47_4
  have h6 : block 598 353 152 775 47 0 96 = 1303836600 := advance (by decide) h5 b_47_5
  have h7 : block 598 353 152 775 47 0 106 = 1324405880 := advance (by decide) h6 b_47_6
  exact h7
private theorem b_48_0 : block 598 353 152 775 48 0 16 = 313172135 := by decide +kernel
private theorem b_48_1 : block 598 353 152 775 48 16 32 = 279474876 := by decide +kernel
private theorem b_48_2 : block 598 353 152 775 48 32 48 = 242829845 := by decide +kernel
private theorem b_48_3 : block 598 353 152 775 48 48 64 = 202623603 := by decide +kernel
private theorem b_48_4 : block 598 353 152 775 48 64 80 = 153003007 := by decide +kernel
private theorem b_48_5 : block 598 353 152 775 48 80 96 = 88868249 := by decide +kernel
private theorem b_48_6 : block 598 353 152 775 48 96 105 = 15528540 := by decide +kernel
private theorem row_48 : row 598 353 152 775 48 = 1295500255 := by
  rw [row_eq_block 598 353 152 775 48]
  have h0 : block 598 353 152 775 48 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 48 0 16 = 313172135 := advance (by decide) h0 b_48_0
  have h2 : block 598 353 152 775 48 0 32 = 592647011 := advance (by decide) h1 b_48_1
  have h3 : block 598 353 152 775 48 0 48 = 835476856 := advance (by decide) h2 b_48_2
  have h4 : block 598 353 152 775 48 0 64 = 1038100459 := advance (by decide) h3 b_48_3
  have h5 : block 598 353 152 775 48 0 80 = 1191103466 := advance (by decide) h4 b_48_4
  have h6 : block 598 353 152 775 48 0 96 = 1279971715 := advance (by decide) h5 b_48_5
  have h7 : block 598 353 152 775 48 0 105 = 1295500255 := advance (by decide) h6 b_48_6
  exact h7
private theorem b_49_0 : block 598 353 152 775 49 0 16 = 311066985 := by decide +kernel
private theorem b_49_1 : block 598 353 152 775 49 16 32 = 276792958 := by decide +kernel
private theorem b_49_2 : block 598 353 152 775 49 32 48 = 239518593 := by decide +kernel
private theorem b_49_3 : block 598 353 152 775 49 48 64 = 198511369 := by decide +kernel
private theorem b_49_4 : block 598 353 152 775 49 64 80 = 147642431 := by decide +kernel
private theorem b_49_5 : block 598 353 152 775 49 80 96 = 82018297 := by decide +kernel
private theorem b_49_6 : block 598 353 152 775 49 96 104 = 11115943 := by decide +kernel
private theorem row_49 : row 598 353 152 775 49 = 1266666576 := by
  rw [row_eq_block 598 353 152 775 49]
  have h0 : block 598 353 152 775 49 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 49 0 16 = 311066985 := advance (by decide) h0 b_49_0
  have h2 : block 598 353 152 775 49 0 32 = 587859943 := advance (by decide) h1 b_49_1
  have h3 : block 598 353 152 775 49 0 48 = 827378536 := advance (by decide) h2 b_49_2
  have h4 : block 598 353 152 775 49 0 64 = 1025889905 := advance (by decide) h3 b_49_3
  have h5 : block 598 353 152 775 49 0 80 = 1173532336 := advance (by decide) h4 b_49_4
  have h6 : block 598 353 152 775 49 0 96 = 1255550633 := advance (by decide) h5 b_49_5
  have h7 : block 598 353 152 775 49 0 104 = 1266666576 := advance (by decide) h6 b_49_6
  exact h7
private theorem b_50_0 : block 598 353 152 775 50 0 16 = 308904731 := by decide +kernel
private theorem b_50_1 : block 598 353 152 775 50 16 32 = 274043952 := by decide +kernel
private theorem b_50_2 : block 598 353 152 775 50 32 48 = 236130269 := by decide +kernel
private theorem b_50_3 : block 598 353 152 775 50 48 64 = 194299791 := by decide +kernel
private theorem b_50_4 : block 598 353 152 775 50 64 80 = 142159471 := by decide +kernel
private theorem b_50_5 : block 598 353 152 775 50 80 96 = 75025625 := by decide +kernel
private theorem b_50_6 : block 598 353 152 775 50 96 102 = 7344316 := by decide +kernel
private theorem row_50 : row 598 353 152 775 50 = 1237908155 := by
  rw [row_eq_block 598 353 152 775 50]
  have h0 : block 598 353 152 775 50 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 50 0 16 = 308904731 := advance (by decide) h0 b_50_0
  have h2 : block 598 353 152 775 50 0 32 = 582948683 := advance (by decide) h1 b_50_1
  have h3 : block 598 353 152 775 50 0 48 = 819078952 := advance (by decide) h2 b_50_2
  have h4 : block 598 353 152 775 50 0 64 = 1013378743 := advance (by decide) h3 b_50_3
  have h5 : block 598 353 152 775 50 0 80 = 1155538214 := advance (by decide) h4 b_50_4
  have h6 : block 598 353 152 775 50 0 96 = 1230563839 := advance (by decide) h5 b_50_5
  have h7 : block 598 353 152 775 50 0 102 = 1237908155 := advance (by decide) h6 b_50_6
  exact h7
private theorem b_51_0 : block 598 353 152 775 51 0 16 = 306684061 := by decide +kernel
private theorem b_51_1 : block 598 353 152 775 51 16 32 = 271226546 := by decide +kernel
private theorem b_51_2 : block 598 353 152 775 51 32 48 = 232663561 := by decide +kernel
private theorem b_51_3 : block 598 353 152 775 51 48 64 = 189975796 := by decide +kernel
private theorem b_51_4 : block 598 353 152 775 51 64 80 = 136536943 := by decide +kernel
private theorem b_51_5 : block 598 353 152 775 51 80 96 = 67870969 := by decide +kernel
private theorem b_51_6 : block 598 353 152 775 51 96 101 = 4400461 := by decide +kernel
private theorem row_51 : row 598 353 152 775 51 = 1209358337 := by
  rw [row_eq_block 598 353 152 775 51]
  have h0 : block 598 353 152 775 51 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 51 0 16 = 306684061 := advance (by decide) h0 b_51_0
  have h2 : block 598 353 152 775 51 0 32 = 577910607 := advance (by decide) h1 b_51_1
  have h3 : block 598 353 152 775 51 0 48 = 810574168 := advance (by decide) h2 b_51_2
  have h4 : block 598 353 152 775 51 0 64 = 1000549964 := advance (by decide) h3 b_51_3
  have h5 : block 598 353 152 775 51 0 80 = 1137086907 := advance (by decide) h4 b_51_4
  have h6 : block 598 353 152 775 51 0 96 = 1204957876 := advance (by decide) h5 b_51_5
  have h7 : block 598 353 152 775 51 0 101 = 1209358337 := advance (by decide) h6 b_51_6
  exact h7
private theorem b_52_0 : block 598 353 152 775 52 0 16 = 304403663 := by decide +kernel
private theorem b_52_1 : block 598 353 152 775 52 16 32 = 268339428 := by decide +kernel
private theorem b_52_2 : block 598 353 152 775 52 32 48 = 229117157 := by decide +kernel
private theorem b_52_3 : block 598 353 152 775 52 48 64 = 185547730 := by decide +kernel
private theorem b_52_4 : block 598 353 152 775 52 64 80 = 130788251 := by decide +kernel
private theorem b_52_5 : block 598 353 152 775 52 80 96 = 60569753 := by decide +kernel
private theorem b_52_6 : block 598 353 152 775 52 96 99 = 2126616 := by decide +kernel
private theorem row_52 : row 598 353 152 775 52 = 1180892598 := by
  rw [row_eq_block 598 353 152 775 52]
  have h0 : block 598 353 152 775 52 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 52 0 16 = 304403663 := advance (by decide) h0 b_52_0
  have h2 : block 598 353 152 775 52 0 32 = 572743091 := advance (by decide) h1 b_52_1
  have h3 : block 598 353 152 775 52 0 48 = 801860248 := advance (by decide) h2 b_52_2
  have h4 : block 598 353 152 775 52 0 64 = 987407978 := advance (by decide) h3 b_52_3
  have h5 : block 598 353 152 775 52 0 80 = 1118196229 := advance (by decide) h4 b_52_4
  have h6 : block 598 353 152 775 52 0 96 = 1178765982 := advance (by decide) h5 b_52_5
  have h7 : block 598 353 152 775 52 0 99 = 1180892598 := advance (by decide) h6 b_52_6
  exact h7

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (45 + r)) 8 = 10250532452 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (45 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (45 + r)) 1 = 1382420380 := advanceRow h0 row_45
  have h2 : sumTo (fun r => row 598 353 152 775 (45 + r)) 2 = 2735800651 := advanceRow h1 row_46
  have h3 : sumTo (fun r => row 598 353 152 775 (45 + r)) 3 = 4060206531 := advanceRow h2 row_47
  have h4 : sumTo (fun r => row 598 353 152 775 (45 + r)) 4 = 5355706786 := advanceRow h3 row_48
  have h5 : sumTo (fun r => row 598 353 152 775 (45 + r)) 5 = 6622373362 := advanceRow h4 row_49
  have h6 : sumTo (fun r => row 598 353 152 775 (45 + r)) 6 = 7860281517 := advanceRow h5 row_50
  have h7 : sumTo (fun r => row 598 353 152 775 (45 + r)) 7 = 9069639854 := advanceRow h6 row_51
  have h8 : sumTo (fun r => row 598 353 152 775 (45 + r)) 8 = 10250532452 := advanceRow h7 row_52
  exact h8

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank12
