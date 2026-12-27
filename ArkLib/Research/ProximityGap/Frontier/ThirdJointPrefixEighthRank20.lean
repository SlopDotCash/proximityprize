/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 20..20 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank20
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_20_0 : block 530 525 231 1220 20 0 16 = 330569904 := by decide +kernel
private theorem b_20_1 : block 530 525 231 1220 20 16 32 = 312456368 := by decide +kernel
private theorem b_20_2 : block 530 525 231 1220 20 32 48 = 294359797 := by decide +kernel
private theorem b_20_3 : block 530 525 231 1220 20 48 64 = 276571831 := by decide +kernel
private theorem b_20_4 : block 530 525 231 1220 20 64 80 = 259783825 := by decide +kernel
private theorem b_20_5 : block 530 525 231 1220 20 80 96 = 244924621 := by decide +kernel
private theorem b_20_6 : block 530 525 231 1220 20 96 112 = 232807935 := by decide +kernel
private theorem b_20_7 : block 530 525 231 1220 20 112 128 = 222915609 := by decide +kernel
private theorem b_20_8 : block 530 525 231 1220 20 128 144 = 212962784 := by decide +kernel
private theorem b_20_9 : block 530 525 231 1220 20 144 160 = 200486823 := by decide +kernel
private theorem b_20_10 : block 530 525 231 1220 20 160 176 = 183040989 := by decide +kernel
private theorem b_20_11 : block 530 525 231 1220 20 176 192 = 158171144 := by decide +kernel
private theorem b_20_12 : block 530 525 231 1220 20 192 208 = 123397000 := by decide +kernel
private theorem b_20_13 : block 530 525 231 1220 20 208 212 = 24018030 := by decide +kernel
private theorem row_20 : row 530 525 231 1220 20 = 3076466660 := by
  rw [row_eq_block 530 525 231 1220 20]
  have h0 : block 530 525 231 1220 20 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 20 0 16 = 330569904 := advance (by decide) h0 b_20_0
  have h2 : block 530 525 231 1220 20 0 32 = 643026272 := advance (by decide) h1 b_20_1
  have h3 : block 530 525 231 1220 20 0 48 = 937386069 := advance (by decide) h2 b_20_2
  have h4 : block 530 525 231 1220 20 0 64 = 1213957900 := advance (by decide) h3 b_20_3
  have h5 : block 530 525 231 1220 20 0 80 = 1473741725 := advance (by decide) h4 b_20_4
  have h6 : block 530 525 231 1220 20 0 96 = 1718666346 := advance (by decide) h5 b_20_5
  have h7 : block 530 525 231 1220 20 0 112 = 1951474281 := advance (by decide) h6 b_20_6
  have h8 : block 530 525 231 1220 20 0 128 = 2174389890 := advance (by decide) h7 b_20_7
  have h9 : block 530 525 231 1220 20 0 144 = 2387352674 := advance (by decide) h8 b_20_8
  have h10 : block 530 525 231 1220 20 0 160 = 2587839497 := advance (by decide) h9 b_20_9
  have h11 : block 530 525 231 1220 20 0 176 = 2770880486 := advance (by decide) h10 b_20_10
  have h12 : block 530 525 231 1220 20 0 192 = 2929051630 := advance (by decide) h11 b_20_11
  have h13 : block 530 525 231 1220 20 0 208 = 3052448630 := advance (by decide) h12 b_20_12
  have h14 : block 530 525 231 1220 20 0 212 = 3076466660 := advance (by decide) h13 b_20_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (20 + r)) 1 = 3076466660 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (20 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (20 + r)) 1 = 3076466660 := advanceRow h0 row_20
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank20
