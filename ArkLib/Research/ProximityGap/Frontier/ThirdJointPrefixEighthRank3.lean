/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 3..3 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank3
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_3_0 : block 530 525 231 1220 3 0 16 = 359438352 := by decide +kernel
private theorem b_3_1 : block 530 525 231 1220 3 16 32 = 341324816 := by decide +kernel
private theorem b_3_2 : block 530 525 231 1220 3 32 48 = 323211280 := by decide +kernel
private theorem b_3_3 : block 530 525 231 1220 3 48 64 = 305097915 := by decide +kernel
private theorem b_3_4 : block 530 525 231 1220 3 64 80 = 287062297 := by decide +kernel
private theorem b_3_5 : block 530 525 231 1220 3 80 96 = 269580512 := by decide +kernel
private theorem b_3_6 : block 530 525 231 1220 3 96 112 = 253626791 := by decide +kernel
private theorem b_3_7 : block 530 525 231 1220 3 112 128 = 240689157 := by decide +kernel
private theorem b_3_8 : block 530 525 231 1220 3 128 144 = 230648224 := by decide +kernel
private theorem b_3_9 : block 530 525 231 1220 3 144 160 = 221932391 := by decide +kernel
private theorem b_3_10 : block 530 525 231 1220 3 160 176 = 212146077 := by decide +kernel
private theorem b_3_11 : block 530 525 231 1220 3 176 192 = 198835144 := by decide +kernel
private theorem b_3_12 : block 530 525 231 1220 3 192 208 = 179519304 := by decide +kernel
private theorem b_3_13 : block 530 525 231 1220 3 208 224 = 151708360 := by decide +kernel
private theorem b_3_14 : block 530 525 231 1220 3 224 229 = 40036515 := by decide +kernel
private theorem row_3 : row 530 525 231 1220 3 = 3614857135 := by
  rw [row_eq_block 530 525 231 1220 3]
  have h0 : block 530 525 231 1220 3 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 3 0 16 = 359438352 := advance (by decide) h0 b_3_0
  have h2 : block 530 525 231 1220 3 0 32 = 700763168 := advance (by decide) h1 b_3_1
  have h3 : block 530 525 231 1220 3 0 48 = 1023974448 := advance (by decide) h2 b_3_2
  have h4 : block 530 525 231 1220 3 0 64 = 1329072363 := advance (by decide) h3 b_3_3
  have h5 : block 530 525 231 1220 3 0 80 = 1616134660 := advance (by decide) h4 b_3_4
  have h6 : block 530 525 231 1220 3 0 96 = 1885715172 := advance (by decide) h5 b_3_5
  have h7 : block 530 525 231 1220 3 0 112 = 2139341963 := advance (by decide) h6 b_3_6
  have h8 : block 530 525 231 1220 3 0 128 = 2380031120 := advance (by decide) h7 b_3_7
  have h9 : block 530 525 231 1220 3 0 144 = 2610679344 := advance (by decide) h8 b_3_8
  have h10 : block 530 525 231 1220 3 0 160 = 2832611735 := advance (by decide) h9 b_3_9
  have h11 : block 530 525 231 1220 3 0 176 = 3044757812 := advance (by decide) h10 b_3_10
  have h12 : block 530 525 231 1220 3 0 192 = 3243592956 := advance (by decide) h11 b_3_11
  have h13 : block 530 525 231 1220 3 0 208 = 3423112260 := advance (by decide) h12 b_3_12
  have h14 : block 530 525 231 1220 3 0 224 = 3574820620 := advance (by decide) h13 b_3_13
  have h15 : block 530 525 231 1220 3 0 229 = 3614857135 := advance (by decide) h14 b_3_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (3 + r)) 1 = 3614857135 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (3 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (3 + r)) 1 = 3614857135 := advanceRow h0 row_3
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank3
