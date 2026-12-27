/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 18..18 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank18
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_18_0 : block 530 525 231 1220 18 0 16 = 333966192 := by decide +kernel
private theorem b_18_1 : block 530 525 231 1220 18 16 32 = 315852656 := by decide +kernel
private theorem b_18_2 : block 530 525 231 1220 18 32 48 = 297745560 := by decide +kernel
private theorem b_18_3 : block 530 525 231 1220 18 48 64 = 279854935 := by decide +kernel
private theorem b_18_4 : block 530 525 231 1220 18 64 80 = 262799481 := by decide +kernel
private theorem b_18_5 : block 530 525 231 1220 18 80 96 = 247483401 := by decide +kernel
private theorem b_18_6 : block 530 525 231 1220 18 96 112 = 234965928 := by decide +kernel
private theorem b_18_7 : block 530 525 231 1220 18 112 128 = 224916313 := by decide +kernel
private theorem b_18_8 : block 530 525 231 1220 18 128 144 = 215254304 := by decide +kernel
private theorem b_18_9 : block 530 525 231 1220 18 144 160 = 203527911 := by decide +kernel
private theorem b_18_10 : block 530 525 231 1220 18 160 176 = 187290397 := by decide +kernel
private theorem b_18_11 : block 530 525 231 1220 18 176 192 = 164087624 := by decide +kernel
private theorem b_18_12 : block 530 525 231 1220 18 192 208 = 131439304 := by decide +kernel
private theorem b_18_13 : block 530 525 231 1220 18 208 214 = 38515910 := by decide +kernel
private theorem row_18 : row 530 525 231 1220 18 = 3137699916 := by
  rw [row_eq_block 530 525 231 1220 18]
  have h0 : block 530 525 231 1220 18 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 18 0 16 = 333966192 := advance (by decide) h0 b_18_0
  have h2 : block 530 525 231 1220 18 0 32 = 649818848 := advance (by decide) h1 b_18_1
  have h3 : block 530 525 231 1220 18 0 48 = 947564408 := advance (by decide) h2 b_18_2
  have h4 : block 530 525 231 1220 18 0 64 = 1227419343 := advance (by decide) h3 b_18_3
  have h5 : block 530 525 231 1220 18 0 80 = 1490218824 := advance (by decide) h4 b_18_4
  have h6 : block 530 525 231 1220 18 0 96 = 1737702225 := advance (by decide) h5 b_18_5
  have h7 : block 530 525 231 1220 18 0 112 = 1972668153 := advance (by decide) h6 b_18_6
  have h8 : block 530 525 231 1220 18 0 128 = 2197584466 := advance (by decide) h7 b_18_7
  have h9 : block 530 525 231 1220 18 0 144 = 2412838770 := advance (by decide) h8 b_18_8
  have h10 : block 530 525 231 1220 18 0 160 = 2616366681 := advance (by decide) h9 b_18_9
  have h11 : block 530 525 231 1220 18 0 176 = 2803657078 := advance (by decide) h10 b_18_10
  have h12 : block 530 525 231 1220 18 0 192 = 2967744702 := advance (by decide) h11 b_18_11
  have h13 : block 530 525 231 1220 18 0 208 = 3099184006 := advance (by decide) h12 b_18_12
  have h14 : block 530 525 231 1220 18 0 214 = 3137699916 := advance (by decide) h13 b_18_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (18 + r)) 1 = 3137699916 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (18 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (18 + r)) 1 = 3137699916 := advanceRow h0 row_18
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank18
