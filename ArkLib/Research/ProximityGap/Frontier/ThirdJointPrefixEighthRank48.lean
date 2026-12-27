/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 81..85 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank48
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_81_0 : block 530 525 231 1220 81 0 16 = 253235663 := by decide +kernel
private theorem b_81_1 : block 530 525 231 1220 81 16 32 = 237331422 := by decide +kernel
private theorem b_81_2 : block 530 525 231 1220 81 32 48 = 220611507 := by decide +kernel
private theorem b_81_3 : block 530 525 231 1220 81 48 64 = 202959439 := by decide +kernel
private theorem b_81_4 : block 530 525 231 1220 81 64 80 = 184088568 := by decide +kernel
private theorem b_81_5 : block 530 525 231 1220 81 80 96 = 160540704 := by decide +kernel
private theorem b_81_6 : block 530 525 231 1220 81 96 112 = 127889895 := by decide +kernel
private theorem b_81_7 : block 530 525 231 1220 81 112 128 = 83617369 := by decide +kernel
private theorem b_81_8 : block 530 525 231 1220 81 128 142 = 25848371 := by decide +kernel
private theorem row_81 : row 530 525 231 1220 81 = 1496122938 := by
  rw [row_eq_block 530 525 231 1220 81]
  have h0 : block 530 525 231 1220 81 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 81 0 16 = 253235663 := advance (by decide) h0 b_81_0
  have h2 : block 530 525 231 1220 81 0 32 = 490567085 := advance (by decide) h1 b_81_1
  have h3 : block 530 525 231 1220 81 0 48 = 711178592 := advance (by decide) h2 b_81_2
  have h4 : block 530 525 231 1220 81 0 64 = 914138031 := advance (by decide) h3 b_81_3
  have h5 : block 530 525 231 1220 81 0 80 = 1098226599 := advance (by decide) h4 b_81_4
  have h6 : block 530 525 231 1220 81 0 96 = 1258767303 := advance (by decide) h5 b_81_5
  have h7 : block 530 525 231 1220 81 0 112 = 1386657198 := advance (by decide) h6 b_81_6
  have h8 : block 530 525 231 1220 81 0 128 = 1470274567 := advance (by decide) h7 b_81_7
  have h9 : block 530 525 231 1220 81 0 142 = 1496122938 := advance (by decide) h8 b_81_8
  exact h9
private theorem b_82_0 : block 530 525 231 1220 82 0 16 = 252435643 := by decide +kernel
private theorem b_82_1 : block 530 525 231 1220 82 16 32 = 236351520 := by decide +kernel
private theorem b_82_2 : block 530 525 231 1220 82 32 48 = 219397109 := by decide +kernel
private theorem b_82_3 : block 530 525 231 1220 82 48 64 = 201455931 := by decide +kernel
private theorem b_82_4 : block 530 525 231 1220 82 64 80 = 182192903 := by decide +kernel
private theorem b_82_5 : block 530 525 231 1220 82 80 96 = 157909920 := by decide +kernel
private theorem b_82_6 : block 530 525 231 1220 82 96 112 = 124274023 := by decide +kernel
private theorem b_82_7 : block 530 525 231 1220 82 112 128 = 78787033 := by decide +kernel
private theorem b_82_8 : block 530 525 231 1220 82 128 140 = 20730424 := by decide +kernel
private theorem row_82 : row 530 525 231 1220 82 = 1473534506 := by
  rw [row_eq_block 530 525 231 1220 82]
  have h0 : block 530 525 231 1220 82 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 82 0 16 = 252435643 := advance (by decide) h0 b_82_0
  have h2 : block 530 525 231 1220 82 0 32 = 488787163 := advance (by decide) h1 b_82_1
  have h3 : block 530 525 231 1220 82 0 48 = 708184272 := advance (by decide) h2 b_82_2
  have h4 : block 530 525 231 1220 82 0 64 = 909640203 := advance (by decide) h3 b_82_3
  have h5 : block 530 525 231 1220 82 0 80 = 1091833106 := advance (by decide) h4 b_82_4
  have h6 : block 530 525 231 1220 82 0 96 = 1249743026 := advance (by decide) h5 b_82_5
  have h7 : block 530 525 231 1220 82 0 112 = 1374017049 := advance (by decide) h6 b_82_6
  have h8 : block 530 525 231 1220 82 0 128 = 1452804082 := advance (by decide) h7 b_82_7
  have h9 : block 530 525 231 1220 82 0 140 = 1473534506 := advance (by decide) h8 b_82_8
  exact h9
private theorem b_83_0 : block 530 525 231 1220 83 0 16 = 251628711 := by decide +kernel
private theorem b_83_1 : block 530 525 231 1220 83 16 32 = 235354466 := by decide +kernel
private theorem b_83_2 : block 530 525 231 1220 83 32 48 = 218155319 := by decide +kernel
private theorem b_83_3 : block 530 525 231 1220 83 48 64 = 199914791 := by decide +kernel
private theorem b_83_4 : block 530 525 231 1220 83 64 80 = 180237293 := by decide +kernel
private theorem b_83_5 : block 530 525 231 1220 83 80 96 = 155191328 := by decide +kernel
private theorem b_83_6 : block 530 525 231 1220 83 96 112 = 120547815 := by decide +kernel
private theorem b_83_7 : block 530 525 231 1220 83 112 128 = 73823833 := by decide +kernel
private theorem b_83_8 : block 530 525 231 1220 83 128 139 = 16200575 := by decide +kernel
private theorem row_83 : row 530 525 231 1220 83 = 1451054131 := by
  rw [row_eq_block 530 525 231 1220 83]
  have h0 : block 530 525 231 1220 83 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 83 0 16 = 251628711 := advance (by decide) h0 b_83_0
  have h2 : block 530 525 231 1220 83 0 32 = 486983177 := advance (by decide) h1 b_83_1
  have h3 : block 530 525 231 1220 83 0 48 = 705138496 := advance (by decide) h2 b_83_2
  have h4 : block 530 525 231 1220 83 0 64 = 905053287 := advance (by decide) h3 b_83_3
  have h5 : block 530 525 231 1220 83 0 80 = 1085290580 := advance (by decide) h4 b_83_4
  have h6 : block 530 525 231 1220 83 0 96 = 1240481908 := advance (by decide) h5 b_83_5
  have h7 : block 530 525 231 1220 83 0 112 = 1361029723 := advance (by decide) h6 b_83_6
  have h8 : block 530 525 231 1220 83 0 128 = 1434853556 := advance (by decide) h7 b_83_7
  have h9 : block 530 525 231 1220 83 0 139 = 1451054131 := advance (by decide) h8 b_83_8
  exact h9
private theorem b_84_0 : block 530 525 231 1220 84 0 16 = 250813523 := by decide +kernel
private theorem b_84_1 : block 530 525 231 1220 84 16 32 = 234338916 := by decide +kernel
private theorem b_84_2 : block 530 525 231 1220 84 32 48 = 216884793 := by decide +kernel
private theorem b_84_3 : block 530 525 231 1220 84 48 64 = 198334675 := by decide +kernel
private theorem b_84_4 : block 530 525 231 1220 84 64 80 = 178224928 := by decide +kernel
private theorem b_84_5 : block 530 525 231 1220 84 80 96 = 152393312 := by decide +kernel
private theorem b_84_6 : block 530 525 231 1220 84 96 112 = 116721703 := by decide +kernel
private theorem b_84_7 : block 530 525 231 1220 84 112 128 = 68740249 := by decide +kernel
private theorem b_84_8 : block 530 525 231 1220 84 128 137 = 12142140 := by decide +kernel
private theorem row_84 : row 530 525 231 1220 84 = 1428594239 := by
  rw [row_eq_block 530 525 231 1220 84]
  have h0 : block 530 525 231 1220 84 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 84 0 16 = 250813523 := advance (by decide) h0 b_84_0
  have h2 : block 530 525 231 1220 84 0 32 = 485152439 := advance (by decide) h1 b_84_1
  have h3 : block 530 525 231 1220 84 0 48 = 702037232 := advance (by decide) h2 b_84_2
  have h4 : block 530 525 231 1220 84 0 64 = 900371907 := advance (by decide) h3 b_84_3
  have h5 : block 530 525 231 1220 84 0 80 = 1078596835 := advance (by decide) h4 b_84_4
  have h6 : block 530 525 231 1220 84 0 96 = 1230990147 := advance (by decide) h5 b_84_5
  have h7 : block 530 525 231 1220 84 0 112 = 1347711850 := advance (by decide) h6 b_84_6
  have h8 : block 530 525 231 1220 84 0 128 = 1416452099 := advance (by decide) h7 b_84_7
  have h9 : block 530 525 231 1220 84 0 137 = 1428594239 := advance (by decide) h8 b_84_8
  exact h9
private theorem b_85_0 : block 530 525 231 1220 85 0 16 = 249988735 := by decide +kernel
private theorem b_85_1 : block 530 525 231 1220 85 16 32 = 233303526 := by decide +kernel
private theorem b_85_2 : block 530 525 231 1220 85 32 48 = 215584187 := by decide +kernel
private theorem b_85_3 : block 530 525 231 1220 85 48 64 = 196714239 := by decide +kernel
private theorem b_85_4 : block 530 525 231 1220 85 64 80 = 176147398 := by decide +kernel
private theorem b_85_5 : block 530 525 231 1220 85 80 96 = 149503264 := by decide +kernel
private theorem b_85_6 : block 530 525 231 1220 85 96 112 = 112781031 := by decide +kernel
private theorem b_85_7 : block 530 525 231 1220 85 112 128 = 63519577 := by decide +kernel
private theorem b_85_8 : block 530 525 231 1220 85 128 136 = 8699223 := by decide +kernel
private theorem row_85 : row 530 525 231 1220 85 = 1406241180 := by
  rw [row_eq_block 530 525 231 1220 85]
  have h0 : block 530 525 231 1220 85 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 85 0 16 = 249988735 := advance (by decide) h0 b_85_0
  have h2 : block 530 525 231 1220 85 0 32 = 483292261 := advance (by decide) h1 b_85_1
  have h3 : block 530 525 231 1220 85 0 48 = 698876448 := advance (by decide) h2 b_85_2
  have h4 : block 530 525 231 1220 85 0 64 = 895590687 := advance (by decide) h3 b_85_3
  have h5 : block 530 525 231 1220 85 0 80 = 1071738085 := advance (by decide) h4 b_85_4
  have h6 : block 530 525 231 1220 85 0 96 = 1221241349 := advance (by decide) h5 b_85_5
  have h7 : block 530 525 231 1220 85 0 112 = 1334022380 := advance (by decide) h6 b_85_6
  have h8 : block 530 525 231 1220 85 0 128 = 1397541957 := advance (by decide) h7 b_85_7
  have h9 : block 530 525 231 1220 85 0 136 = 1406241180 := advance (by decide) h8 b_85_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (81 + r)) 5 = 7255546994 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (81 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (81 + r)) 1 = 1496122938 := advanceRow h0 row_81
  have h2 : sumTo (fun r => row 530 525 231 1220 (81 + r)) 2 = 2969657444 := advanceRow h1 row_82
  have h3 : sumTo (fun r => row 530 525 231 1220 (81 + r)) 3 = 4420711575 := advanceRow h2 row_83
  have h4 : sumTo (fun r => row 530 525 231 1220 (81 + r)) 4 = 5849305814 := advanceRow h3 row_84
  have h5 : sumTo (fun r => row 530 525 231 1220 (81 + r)) 5 = 7255546994 := advanceRow h4 row_85
  exact h5

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank48
