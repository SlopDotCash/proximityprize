/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 2..2 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank2
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_2_0 : block 530 525 231 1220 2 0 16 = 361136496 := by decide +kernel
private theorem b_2_1 : block 530 525 231 1220 2 16 32 = 343022960 := by decide +kernel
private theorem b_2_2 : block 530 525 231 1220 2 32 48 = 324909424 := by decide +kernel
private theorem b_2_3 : block 530 525 231 1220 2 48 64 = 306795919 := by decide +kernel
private theorem b_2_4 : block 530 525 231 1220 2 64 80 = 288740041 := by decide +kernel
private theorem b_2_5 : block 530 525 231 1220 2 80 96 = 271177360 := by decide +kernel
private theorem b_2_6 : block 530 525 231 1220 2 96 112 = 255034007 := by decide +kernel
private theorem b_2_7 : block 530 525 231 1220 2 112 128 = 241855753 := by decide +kernel
private theorem b_2_8 : block 530 525 231 1220 2 128 144 = 231648032 := by decide +kernel
private theorem b_2_9 : block 530 525 231 1220 2 144 160 = 222969063 := by decide +kernel
private theorem b_2_10 : block 530 525 231 1220 2 160 176 = 213448989 := by decide +kernel
private theorem b_2_11 : block 530 525 231 1220 2 176 192 = 200633672 := by decide +kernel
private theorem b_2_12 : block 530 525 231 1220 2 192 208 = 182042824 := by decide +kernel
private theorem b_2_13 : block 530 525 231 1220 2 208 224 = 155186248 := by decide +kernel
private theorem b_2_14 : block 530 525 231 1220 2 224 230 = 49154966 := by decide +kernel
private theorem row_2 : row 530 525 231 1220 2 = 3647755754 := by
  rw [row_eq_block 530 525 231 1220 2]
  have h0 : block 530 525 231 1220 2 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 2 0 16 = 361136496 := advance (by decide) h0 b_2_0
  have h2 : block 530 525 231 1220 2 0 32 = 704159456 := advance (by decide) h1 b_2_1
  have h3 : block 530 525 231 1220 2 0 48 = 1029068880 := advance (by decide) h2 b_2_2
  have h4 : block 530 525 231 1220 2 0 64 = 1335864799 := advance (by decide) h3 b_2_3
  have h5 : block 530 525 231 1220 2 0 80 = 1624604840 := advance (by decide) h4 b_2_4
  have h6 : block 530 525 231 1220 2 0 96 = 1895782200 := advance (by decide) h5 b_2_5
  have h7 : block 530 525 231 1220 2 0 112 = 2150816207 := advance (by decide) h6 b_2_6
  have h8 : block 530 525 231 1220 2 0 128 = 2392671960 := advance (by decide) h7 b_2_7
  have h9 : block 530 525 231 1220 2 0 144 = 2624319992 := advance (by decide) h8 b_2_8
  have h10 : block 530 525 231 1220 2 0 160 = 2847289055 := advance (by decide) h9 b_2_9
  have h11 : block 530 525 231 1220 2 0 176 = 3060738044 := advance (by decide) h10 b_2_10
  have h12 : block 530 525 231 1220 2 0 192 = 3261371716 := advance (by decide) h11 b_2_11
  have h13 : block 530 525 231 1220 2 0 208 = 3443414540 := advance (by decide) h12 b_2_12
  have h14 : block 530 525 231 1220 2 0 224 = 3598600788 := advance (by decide) h13 b_2_13
  have h15 : block 530 525 231 1220 2 0 230 = 3647755754 := advance (by decide) h14 b_2_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (2 + r)) 1 = 3647755754 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (2 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (2 + r)) 1 = 3647755754 := advanceRow h0 row_2
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank2
