/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 9..9 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank9
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_9_0 : block 530 525 231 1220 9 0 16 = 349249488 := by decide +kernel
private theorem b_9_1 : block 530 525 231 1220 9 16 32 = 331135952 := by decide +kernel
private theorem b_9_2 : block 530 525 231 1220 9 32 48 = 313022416 := by decide +kernel
private theorem b_9_3 : block 530 525 231 1220 9 48 64 = 294923541 := by decide +kernel
private theorem b_9_4 : block 530 525 231 1220 9 64 80 = 277116793 := by decide +kernel
private theorem b_9_5 : block 530 525 231 1220 9 80 96 = 260263688 := by decide +kernel
private theorem b_9_6 : block 530 525 231 1220 9 96 112 = 245615367 := by decide +kernel
private theorem b_9_7 : block 530 525 231 1220 9 112 128 = 234059104 := by decide +kernel
private theorem b_9_8 : block 530 525 231 1220 9 128 144 = 224692832 := by decide +kernel
private theorem b_9_9 : block 530 525 231 1220 9 144 160 = 215325735 := by decide +kernel
private theorem b_9_10 : block 530 525 231 1220 9 160 176 = 203511901 := by decide +kernel
private theorem b_9_11 : block 530 525 231 1220 9 176 192 = 186797192 := by decide +kernel
private theorem b_9_12 : block 530 525 231 1220 9 192 208 = 162701320 := by decide +kernel
private theorem b_9_13 : block 530 525 231 1220 9 208 223 = 121904720 := by decide +kernel
private theorem row_9 : row 530 525 231 1220 9 = 3420320049 := by
  rw [row_eq_block 530 525 231 1220 9]
  have h0 : block 530 525 231 1220 9 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 9 0 16 = 349249488 := advance (by decide) h0 b_9_0
  have h2 : block 530 525 231 1220 9 0 32 = 680385440 := advance (by decide) h1 b_9_1
  have h3 : block 530 525 231 1220 9 0 48 = 993407856 := advance (by decide) h2 b_9_2
  have h4 : block 530 525 231 1220 9 0 64 = 1288331397 := advance (by decide) h3 b_9_3
  have h5 : block 530 525 231 1220 9 0 80 = 1565448190 := advance (by decide) h4 b_9_4
  have h6 : block 530 525 231 1220 9 0 96 = 1825711878 := advance (by decide) h5 b_9_5
  have h7 : block 530 525 231 1220 9 0 112 = 2071327245 := advance (by decide) h6 b_9_6
  have h8 : block 530 525 231 1220 9 0 128 = 2305386349 := advance (by decide) h7 b_9_7
  have h9 : block 530 525 231 1220 9 0 144 = 2530079181 := advance (by decide) h8 b_9_8
  have h10 : block 530 525 231 1220 9 0 160 = 2745404916 := advance (by decide) h9 b_9_9
  have h11 : block 530 525 231 1220 9 0 176 = 2948916817 := advance (by decide) h10 b_9_10
  have h12 : block 530 525 231 1220 9 0 192 = 3135714009 := advance (by decide) h11 b_9_11
  have h13 : block 530 525 231 1220 9 0 208 = 3298415329 := advance (by decide) h12 b_9_12
  have h14 : block 530 525 231 1220 9 0 223 = 3420320049 := advance (by decide) h13 b_9_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (9 + r)) 1 = 3420320049 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (9 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (9 + r)) 1 = 3420320049 := advanceRow h0 row_9
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank9
