/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 17..17 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank17
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_17_0 : block 530 525 231 1220 17 0 16 = 335664336 := by decide +kernel
private theorem b_17_1 : block 530 525 231 1220 17 16 32 = 317550800 := by decide +kernel
private theorem b_17_2 : block 530 525 231 1220 17 32 48 = 299440834 := by decide +kernel
private theorem b_17_3 : block 530 525 231 1220 17 48 64 = 281507719 := by decide +kernel
private theorem b_17_4 : block 530 525 231 1220 17 64 80 = 264340486 := by decide +kernel
private theorem b_17_5 : block 530 525 231 1220 17 80 96 = 248803975 := by decide +kernel
private theorem b_17_6 : block 530 525 231 1220 17 96 112 = 236069707 := by decide +kernel
private theorem b_17_7 : block 530 525 231 1220 17 112 128 = 225913753 := by decide +kernel
private theorem b_17_8 : block 530 525 231 1220 17 128 144 = 216366432 := by decide +kernel
private theorem b_17_9 : block 530 525 231 1220 17 144 160 = 204984103 := by decide +kernel
private theorem b_17_10 : block 530 525 231 1220 17 160 176 = 189320029 := by decide +kernel
private theorem b_17_11 : block 530 525 231 1220 17 176 192 = 166920072 := by decide +kernel
private theorem b_17_12 : block 530 525 231 1220 17 192 208 = 135303944 := by decide +kernel
private theorem b_17_13 : block 530 525 231 1220 17 208 215 = 46352264 := by decide +kernel
private theorem row_17 : row 530 525 231 1220 17 = 3168538454 := by
  rw [row_eq_block 530 525 231 1220 17]
  have h0 : block 530 525 231 1220 17 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 17 0 16 = 335664336 := advance (by decide) h0 b_17_0
  have h2 : block 530 525 231 1220 17 0 32 = 653215136 := advance (by decide) h1 b_17_1
  have h3 : block 530 525 231 1220 17 0 48 = 952655970 := advance (by decide) h2 b_17_2
  have h4 : block 530 525 231 1220 17 0 64 = 1234163689 := advance (by decide) h3 b_17_3
  have h5 : block 530 525 231 1220 17 0 80 = 1498504175 := advance (by decide) h4 b_17_4
  have h6 : block 530 525 231 1220 17 0 96 = 1747308150 := advance (by decide) h5 b_17_5
  have h7 : block 530 525 231 1220 17 0 112 = 1983377857 := advance (by decide) h6 b_17_6
  have h8 : block 530 525 231 1220 17 0 128 = 2209291610 := advance (by decide) h7 b_17_7
  have h9 : block 530 525 231 1220 17 0 144 = 2425658042 := advance (by decide) h8 b_17_8
  have h10 : block 530 525 231 1220 17 0 160 = 2630642145 := advance (by decide) h9 b_17_9
  have h11 : block 530 525 231 1220 17 0 176 = 2819962174 := advance (by decide) h10 b_17_10
  have h12 : block 530 525 231 1220 17 0 192 = 2986882246 := advance (by decide) h11 b_17_11
  have h13 : block 530 525 231 1220 17 0 208 = 3122186190 := advance (by decide) h12 b_17_12
  have h14 : block 530 525 231 1220 17 0 215 = 3168538454 := advance (by decide) h13 b_17_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (17 + r)) 1 = 3168538454 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (17 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (17 + r)) 1 = 3168538454 := advanceRow h0 row_17
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank17
