/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 7..7 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank7
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_7_0 : block 530 525 231 1220 7 0 16 = 352645776 := by decide +kernel
private theorem b_7_1 : block 530 525 231 1220 7 16 32 = 334532240 := by decide +kernel
private theorem b_7_2 : block 530 525 231 1220 7 32 48 = 316418704 := by decide +kernel
private theorem b_7_3 : block 530 525 231 1220 7 48 64 = 298310509 := by decide +kernel
private theorem b_7_4 : block 530 525 231 1220 7 64 80 = 280405081 := by decide +kernel
private theorem b_7_5 : block 530 525 231 1220 7 80 96 = 263312640 := by decide +kernel
private theorem b_7_6 : block 530 525 231 1220 7 96 112 = 248204007 := by decide +kernel
private theorem b_7_7 : block 530 525 231 1220 7 112 128 = 236203033 := by decide +kernel
private theorem b_7_8 : block 530 525 231 1220 7 128 144 = 226681632 := by decide +kernel
private theorem b_7_9 : block 530 525 231 1220 7 144 160 = 217613543 := by decide +kernel
private theorem b_7_10 : block 530 525 231 1220 7 160 176 = 206557469 := by decide +kernel
private theorem b_7_11 : block 530 525 231 1220 7 176 192 = 191059272 := by decide +kernel
private theorem b_7_12 : block 530 525 231 1220 7 192 208 = 168638664 := by decide +kernel
private theorem b_7_13 : block 530 525 231 1220 7 208 224 = 136805448 := by decide +kernel
private theorem b_7_14 : block 530 525 231 1220 7 224 225 = 7234991 := by decide +kernel
private theorem row_7 : row 530 525 231 1220 7 = 3484623009 := by
  rw [row_eq_block 530 525 231 1220 7]
  have h0 : block 530 525 231 1220 7 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 7 0 16 = 352645776 := advance (by decide) h0 b_7_0
  have h2 : block 530 525 231 1220 7 0 32 = 687178016 := advance (by decide) h1 b_7_1
  have h3 : block 530 525 231 1220 7 0 48 = 1003596720 := advance (by decide) h2 b_7_2
  have h4 : block 530 525 231 1220 7 0 64 = 1301907229 := advance (by decide) h3 b_7_3
  have h5 : block 530 525 231 1220 7 0 80 = 1582312310 := advance (by decide) h4 b_7_4
  have h6 : block 530 525 231 1220 7 0 96 = 1845624950 := advance (by decide) h5 b_7_5
  have h7 : block 530 525 231 1220 7 0 112 = 2093828957 := advance (by decide) h6 b_7_6
  have h8 : block 530 525 231 1220 7 0 128 = 2330031990 := advance (by decide) h7 b_7_7
  have h9 : block 530 525 231 1220 7 0 144 = 2556713622 := advance (by decide) h8 b_7_8
  have h10 : block 530 525 231 1220 7 0 160 = 2774327165 := advance (by decide) h9 b_7_9
  have h11 : block 530 525 231 1220 7 0 176 = 2980884634 := advance (by decide) h10 b_7_10
  have h12 : block 530 525 231 1220 7 0 192 = 3171943906 := advance (by decide) h11 b_7_11
  have h13 : block 530 525 231 1220 7 0 208 = 3340582570 := advance (by decide) h12 b_7_12
  have h14 : block 530 525 231 1220 7 0 224 = 3477388018 := advance (by decide) h13 b_7_13
  have h15 : block 530 525 231 1220 7 0 225 = 3484623009 := advance (by decide) h14 b_7_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (7 + r)) 1 = 3484623009 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (7 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (7 + r)) 1 = 3484623009 := advanceRow h0 row_7
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank7
