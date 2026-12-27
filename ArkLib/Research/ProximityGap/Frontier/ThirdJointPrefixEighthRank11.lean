/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 11..11 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank11
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_11_0 : block 530 525 231 1220 11 0 16 = 345853200 := by decide +kernel
private theorem b_11_1 : block 530 525 231 1220 11 16 32 = 327739664 := by decide +kernel
private theorem b_11_2 : block 530 525 231 1220 11 32 48 = 309626128 := by decide +kernel
private theorem b_11_3 : block 530 525 231 1220 11 48 64 = 291545383 := by decide +kernel
private theorem b_11_4 : block 530 525 231 1220 11 64 80 = 273861529 := by decide +kernel
private theorem b_11_5 : block 530 525 231 1220 11 80 96 = 257280352 := by decide +kernel
private theorem b_11_6 : block 530 525 231 1220 11 96 112 = 243107879 := by decide +kernel
private theorem b_11_7 : block 530 525 231 1220 11 112 128 = 231970501 := by decide +kernel
private theorem b_11_8 : block 530 525 231 1220 11 128 144 = 222681248 := by decide +kernel
private theorem b_11_9 : block 530 525 231 1220 11 144 160 = 212933223 := by decide +kernel
private theorem b_11_10 : block 530 525 231 1220 11 160 176 = 200279709 := by decide +kernel
private theorem b_11_11 : block 530 525 231 1220 11 176 192 = 182266568 := by decide +kernel
private theorem b_11_12 : block 530 525 231 1220 11 192 208 = 156413512 := by decide +kernel
private theorem b_11_13 : block 530 525 231 1220 11 208 221 = 100999275 := by decide +kernel
private theorem row_11 : row 530 525 231 1220 11 = 3356558171 := by
  rw [row_eq_block 530 525 231 1220 11]
  have h0 : block 530 525 231 1220 11 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 11 0 16 = 345853200 := advance (by decide) h0 b_11_0
  have h2 : block 530 525 231 1220 11 0 32 = 673592864 := advance (by decide) h1 b_11_1
  have h3 : block 530 525 231 1220 11 0 48 = 983218992 := advance (by decide) h2 b_11_2
  have h4 : block 530 525 231 1220 11 0 64 = 1274764375 := advance (by decide) h3 b_11_3
  have h5 : block 530 525 231 1220 11 0 80 = 1548625904 := advance (by decide) h4 b_11_4
  have h6 : block 530 525 231 1220 11 0 96 = 1805906256 := advance (by decide) h5 b_11_5
  have h7 : block 530 525 231 1220 11 0 112 = 2049014135 := advance (by decide) h6 b_11_6
  have h8 : block 530 525 231 1220 11 0 128 = 2280984636 := advance (by decide) h7 b_11_7
  have h9 : block 530 525 231 1220 11 0 144 = 2503665884 := advance (by decide) h8 b_11_8
  have h10 : block 530 525 231 1220 11 0 160 = 2716599107 := advance (by decide) h9 b_11_9
  have h11 : block 530 525 231 1220 11 0 176 = 2916878816 := advance (by decide) h10 b_11_10
  have h12 : block 530 525 231 1220 11 0 192 = 3099145384 := advance (by decide) h11 b_11_11
  have h13 : block 530 525 231 1220 11 0 208 = 3255558896 := advance (by decide) h12 b_11_12
  have h14 : block 530 525 231 1220 11 0 221 = 3356558171 := advance (by decide) h13 b_11_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (11 + r)) 1 = 3356558171 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (11 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (11 + r)) 1 = 3356558171 := advanceRow h0 row_11
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank11
