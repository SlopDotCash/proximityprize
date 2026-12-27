/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 40..41 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank33
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_40_0 : block 530 525 231 1220 40 0 16 = 296641837 := by decide +kernel
private theorem b_40_1 : block 530 525 231 1220 40 16 32 = 279325836 := by decide +kernel
private theorem b_40_2 : block 530 525 231 1220 40 32 48 = 263403617 := by decide +kernel
private theorem b_40_3 : block 530 525 231 1220 40 48 64 = 248788419 := by decide +kernel
private theorem b_40_4 : block 530 525 231 1220 40 64 80 = 235363916 := by decide +kernel
private theorem b_40_5 : block 530 525 231 1220 40 80 96 = 223110261 := by decide +kernel
private theorem b_40_6 : block 530 525 231 1220 40 96 112 = 212161575 := by decide +kernel
private theorem b_40_7 : block 530 525 231 1220 40 112 128 = 199458969 := by decide +kernel
private theorem b_40_8 : block 530 525 231 1220 40 128 144 = 182092384 := by decide +kernel
private theorem b_40_9 : block 530 525 231 1220 40 144 160 = 157615143 := by decide +kernel
private theorem b_40_10 : block 530 525 231 1220 40 160 176 = 123580509 := by decide +kernel
private theorem b_40_11 : block 530 525 231 1220 40 176 192 = 77534344 := by decide +kernel
private theorem row_40 : row 530 525 231 1220 40 = 2499076810 := by
  rw [row_eq_block 530 525 231 1220 40]
  have h0 : block 530 525 231 1220 40 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 40 0 16 = 296641837 := advance (by decide) h0 b_40_0
  have h2 : block 530 525 231 1220 40 0 32 = 575967673 := advance (by decide) h1 b_40_1
  have h3 : block 530 525 231 1220 40 0 48 = 839371290 := advance (by decide) h2 b_40_2
  have h4 : block 530 525 231 1220 40 0 64 = 1088159709 := advance (by decide) h3 b_40_3
  have h5 : block 530 525 231 1220 40 0 80 = 1323523625 := advance (by decide) h4 b_40_4
  have h6 : block 530 525 231 1220 40 0 96 = 1546633886 := advance (by decide) h5 b_40_5
  have h7 : block 530 525 231 1220 40 0 112 = 1758795461 := advance (by decide) h6 b_40_6
  have h8 : block 530 525 231 1220 40 0 128 = 1958254430 := advance (by decide) h7 b_40_7
  have h9 : block 530 525 231 1220 40 0 144 = 2140346814 := advance (by decide) h8 b_40_8
  have h10 : block 530 525 231 1220 40 0 160 = 2297961957 := advance (by decide) h9 b_40_9
  have h11 : block 530 525 231 1220 40 0 176 = 2421542466 := advance (by decide) h10 b_40_10
  have h12 : block 530 525 231 1220 40 0 192 = 2499076810 := advance (by decide) h11 b_40_11
  exact h12
private theorem b_41_0 : block 530 525 231 1220 41 0 16 = 294990797 := by decide +kernel
private theorem b_41_1 : block 530 525 231 1220 41 16 32 = 277891982 := by decide +kernel
private theorem b_41_2 : block 530 525 231 1220 41 32 48 = 262155107 := by decide +kernel
private theorem b_41_3 : block 530 525 231 1220 41 48 64 = 247670639 := by decide +kernel
private theorem b_41_4 : block 530 525 231 1220 41 64 80 = 234322254 := by decide +kernel
private theorem b_41_5 : block 530 525 231 1220 41 80 96 = 222091447 := by decide +kernel
private theorem b_41_6 : block 530 525 231 1220 41 96 112 = 211036199 := by decide +kernel
private theorem b_41_7 : block 530 525 231 1220 41 112 128 = 197977241 := by decide +kernel
private theorem b_41_8 : block 530 525 231 1220 41 128 144 = 180024928 := by decide +kernel
private theorem b_41_9 : block 530 525 231 1220 41 144 160 = 154732583 := by decide +kernel
private theorem b_41_10 : block 530 525 231 1220 41 160 176 = 119653469 := by decide +kernel
private theorem b_41_11 : block 530 525 231 1220 41 176 191 = 69464960 := by decide +kernel
private theorem row_41 : row 530 525 231 1220 41 = 2472011606 := by
  rw [row_eq_block 530 525 231 1220 41]
  have h0 : block 530 525 231 1220 41 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 41 0 16 = 294990797 := advance (by decide) h0 b_41_0
  have h2 : block 530 525 231 1220 41 0 32 = 572882779 := advance (by decide) h1 b_41_1
  have h3 : block 530 525 231 1220 41 0 48 = 835037886 := advance (by decide) h2 b_41_2
  have h4 : block 530 525 231 1220 41 0 64 = 1082708525 := advance (by decide) h3 b_41_3
  have h5 : block 530 525 231 1220 41 0 80 = 1317030779 := advance (by decide) h4 b_41_4
  have h6 : block 530 525 231 1220 41 0 96 = 1539122226 := advance (by decide) h5 b_41_5
  have h7 : block 530 525 231 1220 41 0 112 = 1750158425 := advance (by decide) h6 b_41_6
  have h8 : block 530 525 231 1220 41 0 128 = 1948135666 := advance (by decide) h7 b_41_7
  have h9 : block 530 525 231 1220 41 0 144 = 2128160594 := advance (by decide) h8 b_41_8
  have h10 : block 530 525 231 1220 41 0 160 = 2282893177 := advance (by decide) h9 b_41_9
  have h11 : block 530 525 231 1220 41 0 176 = 2402546646 := advance (by decide) h10 b_41_10
  have h12 : block 530 525 231 1220 41 0 191 = 2472011606 := advance (by decide) h11 b_41_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (40 + r)) 2 = 4971088416 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (40 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (40 + r)) 1 = 2499076810 := advanceRow h0 row_40
  have h2 : sumTo (fun r => row 530 525 231 1220 (40 + r)) 2 = 4971088416 := advanceRow h1 row_41
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank33
