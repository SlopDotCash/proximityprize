/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 21..21 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank21
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_21_0 : block 530 525 231 1220 21 0 16 = 328871760 := by decide +kernel
private theorem b_21_1 : block 530 525 231 1220 21 16 32 = 310758224 := by decide +kernel
private theorem b_21_2 : block 530 525 231 1220 21 32 48 = 292670208 := by decide +kernel
private theorem b_21_3 : block 530 525 231 1220 21 48 64 = 274942663 := by decide +kernel
private theorem b_21_4 : block 530 525 231 1220 21 64 80 = 258317094 := by decide +kernel
private theorem b_21_5 : block 530 525 231 1220 21 80 96 = 243683727 := by decide +kernel
private theorem b_21_6 : block 530 525 231 1220 21 96 112 = 231750689 := by decide +kernel
private theorem b_21_7 : block 530 525 231 1220 21 112 128 = 221908761 := by decide +kernel
private theorem b_21_8 : block 530 525 231 1220 21 128 144 = 211779808 := by decide +kernel
private theorem b_21_9 : block 530 525 231 1220 21 144 160 = 198898343 := by decide +kernel
private theorem b_21_10 : block 530 525 231 1220 21 160 176 = 180817629 := by decide +kernel
private theorem b_21_11 : block 530 525 231 1220 21 176 192 = 155083528 := by decide +kernel
private theorem b_21_12 : block 530 525 231 1220 21 192 208 = 119215752 := by decide +kernel
private theorem b_21_13 : block 530 525 231 1220 21 208 211 = 17376160 := by decide +kernel
private theorem row_21 : row 530 525 231 1220 21 = 3046074346 := by
  rw [row_eq_block 530 525 231 1220 21]
  have h0 : block 530 525 231 1220 21 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 21 0 16 = 328871760 := advance (by decide) h0 b_21_0
  have h2 : block 530 525 231 1220 21 0 32 = 639629984 := advance (by decide) h1 b_21_1
  have h3 : block 530 525 231 1220 21 0 48 = 932300192 := advance (by decide) h2 b_21_2
  have h4 : block 530 525 231 1220 21 0 64 = 1207242855 := advance (by decide) h3 b_21_3
  have h5 : block 530 525 231 1220 21 0 80 = 1465559949 := advance (by decide) h4 b_21_4
  have h6 : block 530 525 231 1220 21 0 96 = 1709243676 := advance (by decide) h5 b_21_5
  have h7 : block 530 525 231 1220 21 0 112 = 1940994365 := advance (by decide) h6 b_21_6
  have h8 : block 530 525 231 1220 21 0 128 = 2162903126 := advance (by decide) h7 b_21_7
  have h9 : block 530 525 231 1220 21 0 144 = 2374682934 := advance (by decide) h8 b_21_8
  have h10 : block 530 525 231 1220 21 0 160 = 2573581277 := advance (by decide) h9 b_21_9
  have h11 : block 530 525 231 1220 21 0 176 = 2754398906 := advance (by decide) h10 b_21_10
  have h12 : block 530 525 231 1220 21 0 192 = 2909482434 := advance (by decide) h11 b_21_11
  have h13 : block 530 525 231 1220 21 0 208 = 3028698186 := advance (by decide) h12 b_21_12
  have h14 : block 530 525 231 1220 21 0 211 = 3046074346 := advance (by decide) h13 b_21_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (21 + r)) 1 = 3046074346 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (21 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (21 + r)) 1 = 3046074346 := advanceRow h0 row_21
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank21
