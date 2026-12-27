/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 14..14 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank14
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_14_0 : block 530 525 231 1220 14 0 16 = 340758768 := by decide +kernel
private theorem b_14_1 : block 530 525 231 1220 14 16 32 = 322645232 := by decide +kernel
private theorem b_14_2 : block 530 525 231 1220 14 32 48 = 304531960 := by decide +kernel
private theorem b_14_3 : block 530 525 231 1220 14 48 64 = 286504087 := by decide +kernel
private theorem b_14_4 : block 530 525 231 1220 14 64 80 = 269050633 := by decide +kernel
private theorem b_14_5 : block 530 525 231 1220 14 80 96 = 252940768 := by decide +kernel
private theorem b_14_6 : block 530 525 231 1220 14 96 112 = 239497637 := by decide +kernel
private theorem b_14_7 : block 530 525 231 1220 14 112 128 = 228915929 := by decide +kernel
private theorem b_14_8 : block 530 525 231 1220 14 128 144 = 219589792 := by decide +kernel
private theorem b_14_9 : block 530 525 231 1220 14 144 160 = 209116775 := by decide +kernel
private theorem b_14_10 : block 530 525 231 1220 14 160 176 = 195050141 := by decide +kernel
private theorem b_14_11 : block 530 525 231 1220 14 176 192 = 174935752 := by decide +kernel
private theorem b_14_12 : block 530 525 231 1220 14 192 208 = 146293320 := by decide +kernel
private theorem b_14_13 : block 530 525 231 1220 14 208 218 = 72096280 := by decide +kernel
private theorem row_14 : row 530 525 231 1220 14 = 3261927074 := by
  rw [row_eq_block 530 525 231 1220 14]
  have h0 : block 530 525 231 1220 14 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 14 0 16 = 340758768 := advance (by decide) h0 b_14_0
  have h2 : block 530 525 231 1220 14 0 32 = 663404000 := advance (by decide) h1 b_14_1
  have h3 : block 530 525 231 1220 14 0 48 = 967935960 := advance (by decide) h2 b_14_2
  have h4 : block 530 525 231 1220 14 0 64 = 1254440047 := advance (by decide) h3 b_14_3
  have h5 : block 530 525 231 1220 14 0 80 = 1523490680 := advance (by decide) h4 b_14_4
  have h6 : block 530 525 231 1220 14 0 96 = 1776431448 := advance (by decide) h5 b_14_5
  have h7 : block 530 525 231 1220 14 0 112 = 2015929085 := advance (by decide) h6 b_14_6
  have h8 : block 530 525 231 1220 14 0 128 = 2244845014 := advance (by decide) h7 b_14_7
  have h9 : block 530 525 231 1220 14 0 144 = 2464434806 := advance (by decide) h8 b_14_8
  have h10 : block 530 525 231 1220 14 0 160 = 2673551581 := advance (by decide) h9 b_14_9
  have h11 : block 530 525 231 1220 14 0 176 = 2868601722 := advance (by decide) h10 b_14_10
  have h12 : block 530 525 231 1220 14 0 192 = 3043537474 := advance (by decide) h11 b_14_11
  have h13 : block 530 525 231 1220 14 0 208 = 3189830794 := advance (by decide) h12 b_14_12
  have h14 : block 530 525 231 1220 14 0 218 = 3261927074 := advance (by decide) h13 b_14_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (14 + r)) 1 = 3261927074 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (14 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (14 + r)) 1 = 3261927074 := advanceRow h0 row_14
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank14
