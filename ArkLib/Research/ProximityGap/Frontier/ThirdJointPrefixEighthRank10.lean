/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 10..10 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank10
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_10_0 : block 530 525 231 1220 10 0 16 = 347551344 := by decide +kernel
private theorem b_10_1 : block 530 525 231 1220 10 16 32 = 329437808 := by decide +kernel
private theorem b_10_2 : block 530 525 231 1220 10 32 48 = 311324272 := by decide +kernel
private theorem b_10_3 : block 530 525 231 1220 10 48 64 = 293233111 := by decide +kernel
private theorem b_10_4 : block 530 525 231 1220 10 64 80 = 275484745 := by decide +kernel
private theorem b_10_5 : block 530 525 231 1220 10 80 96 = 258763440 := by decide +kernel
private theorem b_10_6 : block 530 525 231 1220 10 96 112 = 244351511 := by decide +kernel
private theorem b_10_7 : block 530 525 231 1220 10 112 128 = 233008533 := by decide +kernel
private theorem b_10_8 : block 530 525 231 1220 10 128 144 = 223690784 := by decide +kernel
private theorem b_10_9 : block 530 525 231 1220 10 144 160 = 214143463 := by decide +kernel
private theorem b_10_10 : block 530 525 231 1220 10 160 176 = 201920029 := by decide +kernel
private theorem b_10_11 : block 530 525 231 1220 10 176 192 = 184566344 := by decide +kernel
private theorem b_10_12 : block 530 525 231 1220 10 192 208 = 159602120 := by decide +kernel
private theorem b_10_13 : block 530 525 231 1220 10 208 222 = 111294050 := by decide +kernel
private theorem row_10 : row 530 525 231 1220 10 = 3388371554 := by
  rw [row_eq_block 530 525 231 1220 10]
  have h0 : block 530 525 231 1220 10 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 10 0 16 = 347551344 := advance (by decide) h0 b_10_0
  have h2 : block 530 525 231 1220 10 0 32 = 676989152 := advance (by decide) h1 b_10_1
  have h3 : block 530 525 231 1220 10 0 48 = 988313424 := advance (by decide) h2 b_10_2
  have h4 : block 530 525 231 1220 10 0 64 = 1281546535 := advance (by decide) h3 b_10_3
  have h5 : block 530 525 231 1220 10 0 80 = 1557031280 := advance (by decide) h4 b_10_4
  have h6 : block 530 525 231 1220 10 0 96 = 1815794720 := advance (by decide) h5 b_10_5
  have h7 : block 530 525 231 1220 10 0 112 = 2060146231 := advance (by decide) h6 b_10_6
  have h8 : block 530 525 231 1220 10 0 128 = 2293154764 := advance (by decide) h7 b_10_7
  have h9 : block 530 525 231 1220 10 0 144 = 2516845548 := advance (by decide) h8 b_10_8
  have h10 : block 530 525 231 1220 10 0 160 = 2730989011 := advance (by decide) h9 b_10_9
  have h11 : block 530 525 231 1220 10 0 176 = 2932909040 := advance (by decide) h10 b_10_10
  have h12 : block 530 525 231 1220 10 0 192 = 3117475384 := advance (by decide) h11 b_10_11
  have h13 : block 530 525 231 1220 10 0 208 = 3277077504 := advance (by decide) h12 b_10_12
  have h14 : block 530 525 231 1220 10 0 222 = 3388371554 := advance (by decide) h13 b_10_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (10 + r)) 1 = 3388371554 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (10 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (10 + r)) 1 = 3388371554 := advanceRow h0 row_10
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank10
