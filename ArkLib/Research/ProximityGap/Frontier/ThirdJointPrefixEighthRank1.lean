/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 1..1 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank1
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_1_0 : block 530 525 231 1220 1 0 16 = 362834640 := by decide +kernel
private theorem b_1_1 : block 530 525 231 1220 1 16 32 = 344721104 := by decide +kernel
private theorem b_1_2 : block 530 525 231 1220 1 32 48 = 326607568 := by decide +kernel
private theorem b_1_3 : block 530 525 231 1220 1 48 64 = 308494033 := by decide +kernel
private theorem b_1_4 : block 530 525 231 1220 1 64 80 = 290422009 := by decide +kernel
private theorem b_1_5 : block 530 525 231 1220 1 80 96 = 272784576 := by decide +kernel
private theorem b_1_6 : block 530 525 231 1220 1 96 112 = 256461455 := by decide +kernel
private theorem b_1_7 : block 530 525 231 1220 1 112 128 = 243041017 := by decide +kernel
private theorem b_1_8 : block 530 525 231 1220 1 128 144 = 232654687 := by decide +kernel
private theorem b_1_9 : block 530 525 231 1220 1 144 160 = 223992103 := by decide +kernel
private theorem b_1_10 : block 530 525 231 1220 1 160 176 = 214717789 := by decide +kernel
private theorem b_1_11 : block 530 525 231 1220 1 176 192 = 202377608 := by decide +kernel
private theorem b_1_12 : block 530 525 231 1220 1 192 208 = 184491272 := by decide +kernel
private theorem b_1_13 : block 530 525 231 1220 1 208 224 = 158568584 := by decide +kernel
private theorem b_1_14 : block 530 525 231 1220 1 224 231 = 58622256 := by decide +kernel
private theorem row_1 : row 530 525 231 1220 1 = 3680790701 := by
  rw [row_eq_block 530 525 231 1220 1]
  have h0 : block 530 525 231 1220 1 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 1 0 16 = 362834640 := advance (by decide) h0 b_1_0
  have h2 : block 530 525 231 1220 1 0 32 = 707555744 := advance (by decide) h1 b_1_1
  have h3 : block 530 525 231 1220 1 0 48 = 1034163312 := advance (by decide) h2 b_1_2
  have h4 : block 530 525 231 1220 1 0 64 = 1342657345 := advance (by decide) h3 b_1_3
  have h5 : block 530 525 231 1220 1 0 80 = 1633079354 := advance (by decide) h4 b_1_4
  have h6 : block 530 525 231 1220 1 0 96 = 1905863930 := advance (by decide) h5 b_1_5
  have h7 : block 530 525 231 1220 1 0 112 = 2162325385 := advance (by decide) h6 b_1_6
  have h8 : block 530 525 231 1220 1 0 128 = 2405366402 := advance (by decide) h7 b_1_7
  have h9 : block 530 525 231 1220 1 0 144 = 2638021089 := advance (by decide) h8 b_1_8
  have h10 : block 530 525 231 1220 1 0 160 = 2862013192 := advance (by decide) h9 b_1_9
  have h11 : block 530 525 231 1220 1 0 176 = 3076730981 := advance (by decide) h10 b_1_10
  have h12 : block 530 525 231 1220 1 0 192 = 3279108589 := advance (by decide) h11 b_1_11
  have h13 : block 530 525 231 1220 1 0 208 = 3463599861 := advance (by decide) h12 b_1_12
  have h14 : block 530 525 231 1220 1 0 224 = 3622168445 := advance (by decide) h13 b_1_13
  have h15 : block 530 525 231 1220 1 0 231 = 3680790701 := advance (by decide) h14 b_1_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (1 + r)) 1 = 3680790701 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (1 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (1 + r)) 1 = 3680790701 := advanceRow h0 row_1
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank1
