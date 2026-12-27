/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 15..15 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank15
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_15_0 : block 530 525 231 1220 15 0 16 = 339060624 := by decide +kernel
private theorem b_15_1 : block 530 525 231 1220 15 16 32 = 320947088 := by decide +kernel
private theorem b_15_2 : block 530 525 231 1220 15 32 48 = 302834322 := by decide +kernel
private theorem b_15_3 : block 530 525 231 1220 15 48 64 = 284832871 := by decide +kernel
private theorem b_15_4 : block 530 525 231 1220 15 64 80 = 267468505 := by decide +kernel
private theorem b_15_5 : block 530 525 231 1220 15 80 96 = 251533676 := by decide +kernel
private theorem b_15_6 : block 530 525 231 1220 15 96 112 = 238334275 := by decide +kernel
private theorem b_15_7 : block 530 525 231 1220 15 112 128 = 227911769 := by decide +kernel
private theorem b_15_8 : block 530 525 231 1220 15 128 144 = 218532384 := by decide +kernel
private theorem b_15_9 : block 530 525 231 1220 15 144 160 = 207776743 := by decide +kernel
private theorem b_15_10 : block 530 525 231 1220 15 160 176 = 193198109 := by decide +kernel
private theorem b_15_11 : block 530 525 231 1220 15 176 192 = 172342344 := by decide +kernel
private theorem b_15_12 : block 530 525 231 1220 15 192 208 = 142729160 := by decide +kernel
private theorem b_15_13 : block 530 525 231 1220 15 208 217 = 63151815 := by decide +kernel
private theorem row_15 : row 530 525 231 1220 15 = 3230653685 := by
  rw [row_eq_block 530 525 231 1220 15]
  have h0 : block 530 525 231 1220 15 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 15 0 16 = 339060624 := advance (by decide) h0 b_15_0
  have h2 : block 530 525 231 1220 15 0 32 = 660007712 := advance (by decide) h1 b_15_1
  have h3 : block 530 525 231 1220 15 0 48 = 962842034 := advance (by decide) h2 b_15_2
  have h4 : block 530 525 231 1220 15 0 64 = 1247674905 := advance (by decide) h3 b_15_3
  have h5 : block 530 525 231 1220 15 0 80 = 1515143410 := advance (by decide) h4 b_15_4
  have h6 : block 530 525 231 1220 15 0 96 = 1766677086 := advance (by decide) h5 b_15_5
  have h7 : block 530 525 231 1220 15 0 112 = 2005011361 := advance (by decide) h6 b_15_6
  have h8 : block 530 525 231 1220 15 0 128 = 2232923130 := advance (by decide) h7 b_15_7
  have h9 : block 530 525 231 1220 15 0 144 = 2451455514 := advance (by decide) h8 b_15_8
  have h10 : block 530 525 231 1220 15 0 160 = 2659232257 := advance (by decide) h9 b_15_9
  have h11 : block 530 525 231 1220 15 0 176 = 2852430366 := advance (by decide) h10 b_15_10
  have h12 : block 530 525 231 1220 15 0 192 = 3024772710 := advance (by decide) h11 b_15_11
  have h13 : block 530 525 231 1220 15 0 208 = 3167501870 := advance (by decide) h12 b_15_12
  have h14 : block 530 525 231 1220 15 0 217 = 3230653685 := advance (by decide) h13 b_15_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (15 + r)) 1 = 3230653685 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (15 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (15 + r)) 1 = 3230653685 := advanceRow h0 row_15
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank15
