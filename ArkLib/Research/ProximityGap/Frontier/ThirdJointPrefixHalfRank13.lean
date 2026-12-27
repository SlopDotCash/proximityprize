/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 53..62 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank13
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_53_0 : block 598 353 152 775 53 0 16 = 302062225 := by decide +kernel
private theorem b_53_1 : block 598 353 152 775 53 16 32 = 265381286 := by decide +kernel
private theorem b_53_2 : block 598 353 152 775 53 32 48 = 225489745 := by decide +kernel
private theorem b_53_3 : block 598 353 152 775 53 48 64 = 181000939 := by decide +kernel
private theorem b_53_4 : block 598 353 152 775 53 64 80 = 124895819 := by decide +kernel
private theorem b_53_5 : block 598 353 152 775 53 80 96 = 53102329 := by decide +kernel
private theorem b_53_6 : block 598 353 152 775 53 96 98 = 713423 := by decide +kernel
private theorem row_53 : row 598 353 152 775 53 = 1152645766 := by
  rw [row_eq_block 598 353 152 775 53]
  have h0 : block 598 353 152 775 53 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 53 0 16 = 302062225 := advance (by decide) h0 b_53_0
  have h2 : block 598 353 152 775 53 0 32 = 567443511 := advance (by decide) h1 b_53_1
  have h3 : block 598 353 152 775 53 0 48 = 792933256 := advance (by decide) h2 b_53_2
  have h4 : block 598 353 152 775 53 0 64 = 973934195 := advance (by decide) h3 b_53_3
  have h5 : block 598 353 152 775 53 0 80 = 1098830014 := advance (by decide) h4 b_53_4
  have h6 : block 598 353 152 775 53 0 96 = 1151932343 := advance (by decide) h5 b_53_5
  have h7 : block 598 353 152 775 53 0 98 = 1152645766 := advance (by decide) h6 b_53_6
  exact h7
private theorem b_54_0 : block 598 353 152 775 54 0 16 = 299658435 := by decide +kernel
private theorem b_54_1 : block 598 353 152 775 54 16 32 = 262350808 := by decide +kernel
private theorem b_54_2 : block 598 353 152 775 54 32 48 = 221780013 := by decide +kernel
private theorem b_54_3 : block 598 353 152 775 54 48 64 = 176345224 := by decide +kernel
private theorem b_54_4 : block 598 353 152 775 54 64 80 = 118873427 := by decide +kernel
private theorem b_54_5 : block 598 353 152 775 54 80 96 = 45484505 := by decide +kernel
private theorem row_54 : row 598 353 152 775 54 = 1124492412 := by
  rw [row_eq_block 598 353 152 775 54]
  have h0 : block 598 353 152 775 54 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 54 0 16 = 299658435 := advance (by decide) h0 b_54_0
  have h2 : block 598 353 152 775 54 0 32 = 562009243 := advance (by decide) h1 b_54_1
  have h3 : block 598 353 152 775 54 0 48 = 783789256 := advance (by decide) h2 b_54_2
  have h4 : block 598 353 152 775 54 0 64 = 960134480 := advance (by decide) h3 b_54_3
  have h5 : block 598 353 152 775 54 0 80 = 1079007907 := advance (by decide) h4 b_54_4
  have h6 : block 598 353 152 775 54 0 96 = 1124492412 := advance (by decide) h5 b_54_5
  exact h6
private theorem b_55_0 : block 598 353 152 775 55 0 16 = 297190981 := by decide +kernel
private theorem b_55_1 : block 598 353 152 775 55 16 32 = 259246682 := by decide +kernel
private theorem b_55_2 : block 598 353 152 775 55 32 48 = 217986649 := by decide +kernel
private theorem b_55_3 : block 598 353 152 775 55 48 64 = 171564296 := by decide +kernel
private theorem b_55_4 : block 598 353 152 775 55 64 80 = 112703107 := by decide +kernel
private theorem b_55_5 : block 598 353 152 775 55 80 95 = 37877150 := by decide +kernel
private theorem row_55 : row 598 353 152 775 55 = 1096568865 := by
  rw [row_eq_block 598 353 152 775 55]
  have h0 : block 598 353 152 775 55 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 55 0 16 = 297190981 := advance (by decide) h0 b_55_0
  have h2 : block 598 353 152 775 55 0 32 = 556437663 := advance (by decide) h1 b_55_1
  have h3 : block 598 353 152 775 55 0 48 = 774424312 := advance (by decide) h2 b_55_2
  have h4 : block 598 353 152 775 55 0 64 = 945988608 := advance (by decide) h3 b_55_3
  have h5 : block 598 353 152 775 55 0 80 = 1058691715 := advance (by decide) h4 b_55_4
  have h6 : block 598 353 152 775 55 0 95 = 1096568865 := advance (by decide) h5 b_55_5
  exact h6
private theorem b_56_0 : block 598 353 152 775 56 0 16 = 294658551 := by decide +kernel
private theorem b_56_1 : block 598 353 152 775 56 16 32 = 256067596 := by decide +kernel
private theorem b_56_2 : block 598 353 152 775 56 32 48 = 214107926 := by decide +kernel
private theorem b_56_3 : block 598 353 152 775 56 48 64 = 166669880 := by decide +kernel
private theorem b_56_4 : block 598 353 152 775 56 64 80 = 106399015 := by decide +kernel
private theorem b_56_5 : block 598 353 152 775 56 80 93 = 30845805 := by decide +kernel
private theorem row_56 : row 598 353 152 775 56 = 1068748773 := by
  rw [row_eq_block 598 353 152 775 56]
  have h0 : block 598 353 152 775 56 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 56 0 16 = 294658551 := advance (by decide) h0 b_56_0
  have h2 : block 598 353 152 775 56 0 32 = 550726147 := advance (by decide) h1 b_56_1
  have h3 : block 598 353 152 775 56 0 48 = 764834073 := advance (by decide) h2 b_56_2
  have h4 : block 598 353 152 775 56 0 64 = 931503953 := advance (by decide) h3 b_56_3
  have h5 : block 598 353 152 775 56 0 80 = 1037902968 := advance (by decide) h4 b_56_4
  have h6 : block 598 353 152 775 56 0 93 = 1068748773 := advance (by decide) h5 b_56_5
  exact h6
private theorem b_57_0 : block 598 353 152 775 57 0 16 = 292059833 := by decide +kernel
private theorem b_57_1 : block 598 353 152 775 57 16 32 = 252812238 := by decide +kernel
private theorem b_57_2 : block 598 353 152 775 57 32 48 = 210140842 := by decide +kernel
private theorem b_57_3 : block 598 353 152 775 57 48 64 = 161645688 := by decide +kernel
private theorem b_57_4 : block 598 353 152 775 57 64 80 = 99942791 := by decide +kernel
private theorem b_57_5 : block 598 353 152 775 57 80 92 = 24568592 := by decide +kernel
private theorem row_57 : row 598 353 152 775 57 = 1041169984 := by
  rw [row_eq_block 598 353 152 775 57]
  have h0 : block 598 353 152 775 57 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 57 0 16 = 292059833 := advance (by decide) h0 b_57_0
  have h2 : block 598 353 152 775 57 0 32 = 544872071 := advance (by decide) h1 b_57_1
  have h3 : block 598 353 152 775 57 0 48 = 755012913 := advance (by decide) h2 b_57_2
  have h4 : block 598 353 152 775 57 0 64 = 916658601 := advance (by decide) h3 b_57_3
  have h5 : block 598 353 152 775 57 0 80 = 1016601392 := advance (by decide) h4 b_57_4
  have h6 : block 598 353 152 775 57 0 92 = 1041169984 := advance (by decide) h5 b_57_5
  exact h6
private theorem b_58_0 : block 598 353 152 775 58 0 16 = 289393515 := by decide +kernel
private theorem b_58_1 : block 598 353 152 775 58 16 32 = 249479296 := by decide +kernel
private theorem b_58_2 : block 598 353 152 775 58 32 48 = 206084446 := by decide +kernel
private theorem b_58_3 : block 598 353 152 775 58 48 64 = 156504232 := by decide +kernel
private theorem b_58_4 : block 598 353 152 775 58 64 80 = 93348967 := by decide +kernel
private theorem b_58_5 : block 598 353 152 775 58 80 90 = 18894749 := by decide +kernel
private theorem row_58 : row 598 353 152 775 58 = 1013705205 := by
  rw [row_eq_block 598 353 152 775 58]
  have h0 : block 598 353 152 775 58 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 58 0 16 = 289393515 := advance (by decide) h0 b_58_0
  have h2 : block 598 353 152 775 58 0 32 = 538872811 := advance (by decide) h1 b_58_1
  have h3 : block 598 353 152 775 58 0 48 = 744957257 := advance (by decide) h2 b_58_2
  have h4 : block 598 353 152 775 58 0 64 = 901461489 := advance (by decide) h3 b_58_3
  have h5 : block 598 353 152 775 58 0 80 = 994810456 := advance (by decide) h4 b_58_4
  have h6 : block 598 353 152 775 58 0 90 = 1013705205 := advance (by decide) h5 b_58_5
  exact h6
private theorem b_59_0 : block 598 353 152 775 59 0 16 = 286658285 := by decide +kernel
private theorem b_59_1 : block 598 353 152 775 59 16 32 = 246067458 := by decide +kernel
private theorem b_59_2 : block 598 353 152 775 59 32 48 = 201934377 := by decide +kernel
private theorem b_59_3 : block 598 353 152 775 59 48 64 = 151228840 := by decide +kernel
private theorem b_59_4 : block 598 353 152 775 59 64 80 = 86598791 := by decide +kernel
private theorem b_59_5 : block 598 353 152 775 59 80 89 = 14006070 := by decide +kernel
private theorem row_59 : row 598 353 152 775 59 = 986493821 := by
  rw [row_eq_block 598 353 152 775 59]
  have h0 : block 598 353 152 775 59 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 59 0 16 = 286658285 := advance (by decide) h0 b_59_0
  have h2 : block 598 353 152 775 59 0 32 = 532725743 := advance (by decide) h1 b_59_1
  have h3 : block 598 353 152 775 59 0 48 = 734660120 := advance (by decide) h2 b_59_2
  have h4 : block 598 353 152 775 59 0 64 = 885888960 := advance (by decide) h3 b_59_3
  have h5 : block 598 353 152 775 59 0 80 = 972487751 := advance (by decide) h4 b_59_4
  have h6 : block 598 353 152 775 59 0 89 = 986493821 := advance (by decide) h5 b_59_5
  exact h6
private theorem b_60_0 : block 598 353 152 775 60 0 16 = 283852831 := by decide +kernel
private theorem b_60_1 : block 598 353 152 775 60 16 32 = 242575412 := by decide +kernel
private theorem b_60_2 : block 598 353 152 775 60 32 48 = 197690917 := by decide +kernel
private theorem b_60_3 : block 598 353 152 775 60 48 64 = 145832404 := by decide +kernel
private theorem b_60_4 : block 598 353 152 775 60 64 80 = 79707175 := by decide +kernel
private theorem b_60_5 : block 598 353 152 775 60 80 87 = 9748841 := by decide +kernel
private theorem row_60 : row 598 353 152 775 60 = 959407580 := by
  rw [row_eq_block 598 353 152 775 60]
  have h0 : block 598 353 152 775 60 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 60 0 16 = 283852831 := advance (by decide) h0 b_60_0
  have h2 : block 598 353 152 775 60 0 32 = 526428243 := advance (by decide) h1 b_60_1
  have h3 : block 598 353 152 775 60 0 48 = 724119160 := advance (by decide) h2 b_60_2
  have h4 : block 598 353 152 775 60 0 64 = 869951564 := advance (by decide) h3 b_60_3
  have h5 : block 598 353 152 775 60 0 80 = 949658739 := advance (by decide) h4 b_60_4
  have h6 : block 598 353 152 775 60 0 87 = 959407580 := advance (by decide) h5 b_60_5
  exact h6
private theorem b_61_0 : block 598 353 152 775 61 0 16 = 280975841 := by decide +kernel
private theorem b_61_1 : block 598 353 152 775 61 16 32 = 239001846 := by decide +kernel
private theorem b_61_2 : block 598 353 152 775 61 32 48 = 193348292 := by decide +kernel
private theorem b_61_3 : block 598 353 152 775 61 48 64 = 140297860 := by decide +kernel
private theorem b_61_4 : block 598 353 152 775 61 64 80 = 72654983 := by decide +kernel
private theorem b_61_5 : block 598 353 152 775 61 80 86 = 6308600 := by decide +kernel
private theorem row_61 : row 598 353 152 775 61 = 932587422 := by
  rw [row_eq_block 598 353 152 775 61]
  have h0 : block 598 353 152 775 61 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 61 0 16 = 280975841 := advance (by decide) h0 b_61_0
  have h2 : block 598 353 152 775 61 0 32 = 519977687 := advance (by decide) h1 b_61_1
  have h3 : block 598 353 152 775 61 0 48 = 713325979 := advance (by decide) h2 b_61_2
  have h4 : block 598 353 152 775 61 0 64 = 853623839 := advance (by decide) h3 b_61_3
  have h5 : block 598 353 152 775 61 0 80 = 926278822 := advance (by decide) h4 b_61_4
  have h6 : block 598 353 152 775 61 0 86 = 932587422 := advance (by decide) h5 b_61_5
  exact h6
private theorem b_62_0 : block 598 353 152 775 62 0 16 = 278026003 := by decide +kernel
private theorem b_62_1 : block 598 353 152 775 62 16 32 = 235345448 := by decide +kernel
private theorem b_62_2 : block 598 353 152 775 62 32 48 = 188908071 := by decide +kernel
private theorem b_62_3 : block 598 353 152 775 62 48 64 = 134638476 := by decide +kernel
private theorem b_62_4 : block 598 353 152 775 62 64 80 = 65457511 := by decide +kernel
private theorem b_62_5 : block 598 353 152 775 62 80 84 = 3528609 := by decide +kernel
private theorem row_62 : row 598 353 152 775 62 = 905904118 := by
  rw [row_eq_block 598 353 152 775 62]
  have h0 : block 598 353 152 775 62 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 62 0 16 = 278026003 := advance (by decide) h0 b_62_0
  have h2 : block 598 353 152 775 62 0 32 = 513371451 := advance (by decide) h1 b_62_1
  have h3 : block 598 353 152 775 62 0 48 = 702279522 := advance (by decide) h2 b_62_2
  have h4 : block 598 353 152 775 62 0 64 = 836917998 := advance (by decide) h3 b_62_3
  have h5 : block 598 353 152 775 62 0 80 = 902375509 := advance (by decide) h4 b_62_4
  have h6 : block 598 353 152 775 62 0 84 = 905904118 := advance (by decide) h5 b_62_5
  exact h6

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (53 + r)) 10 = 10281723946 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (53 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (53 + r)) 1 = 1152645766 := advanceRow h0 row_53
  have h2 : sumTo (fun r => row 598 353 152 775 (53 + r)) 2 = 2277138178 := advanceRow h1 row_54
  have h3 : sumTo (fun r => row 598 353 152 775 (53 + r)) 3 = 3373707043 := advanceRow h2 row_55
  have h4 : sumTo (fun r => row 598 353 152 775 (53 + r)) 4 = 4442455816 := advanceRow h3 row_56
  have h5 : sumTo (fun r => row 598 353 152 775 (53 + r)) 5 = 5483625800 := advanceRow h4 row_57
  have h6 : sumTo (fun r => row 598 353 152 775 (53 + r)) 6 = 6497331005 := advanceRow h5 row_58
  have h7 : sumTo (fun r => row 598 353 152 775 (53 + r)) 7 = 7483824826 := advanceRow h6 row_59
  have h8 : sumTo (fun r => row 598 353 152 775 (53 + r)) 8 = 8443232406 := advanceRow h7 row_60
  have h9 : sumTo (fun r => row 598 353 152 775 (53 + r)) 9 = 9375819828 := advanceRow h8 row_61
  have h10 : sumTo (fun r => row 598 353 152 775 (53 + r)) 10 = 10281723946 := advanceRow h9 row_62
  exact h10

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank13
