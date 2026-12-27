/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 4..4 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank4
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_4_0 : block 530 525 231 1220 4 0 16 = 357740208 := by decide +kernel
private theorem b_4_1 : block 530 525 231 1220 4 16 32 = 339626672 := by decide +kernel
private theorem b_4_2 : block 530 525 231 1220 4 32 48 = 321513136 := by decide +kernel
private theorem b_4_3 : block 530 525 231 1220 4 48 64 = 303400156 := by decide +kernel
private theorem b_4_4 : block 530 525 231 1220 4 64 80 = 285389353 := by decide +kernel
private theorem b_4_5 : block 530 525 231 1220 4 80 96 = 267994608 := by decide +kernel
private theorem b_4_6 : block 530 525 231 1220 4 96 112 = 252240247 := by decide +kernel
private theorem b_4_7 : block 530 525 231 1220 4 112 128 = 239541029 := by decide +kernel
private theorem b_4_8 : block 530 525 231 1220 4 128 144 = 229653472 := by decide +kernel
private theorem b_4_9 : block 530 525 231 1220 4 144 160 = 220880295 := by decide +kernel
private theorem b_4_10 : block 530 525 231 1220 4 160 176 = 210807261 := by decide +kernel
private theorem b_4_11 : block 530 525 231 1220 4 176 192 = 196980232 := by decide +kernel
private theorem b_4_12 : block 530 525 231 1220 4 192 208 = 176918920 := by decide +kernel
private theorem b_4_13 : block 530 525 231 1220 4 208 224 = 148133128 := by decide +kernel
private theorem b_4_14 : block 530 525 231 1220 4 224 228 = 31275982 := by decide +kernel
private theorem row_4 : row 530 525 231 1220 4 = 3582094699 := by
  rw [row_eq_block 530 525 231 1220 4]
  have h0 : block 530 525 231 1220 4 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 4 0 16 = 357740208 := advance (by decide) h0 b_4_0
  have h2 : block 530 525 231 1220 4 0 32 = 697366880 := advance (by decide) h1 b_4_1
  have h3 : block 530 525 231 1220 4 0 48 = 1018880016 := advance (by decide) h2 b_4_2
  have h4 : block 530 525 231 1220 4 0 64 = 1322280172 := advance (by decide) h3 b_4_3
  have h5 : block 530 525 231 1220 4 0 80 = 1607669525 := advance (by decide) h4 b_4_4
  have h6 : block 530 525 231 1220 4 0 96 = 1875664133 := advance (by decide) h5 b_4_5
  have h7 : block 530 525 231 1220 4 0 112 = 2127904380 := advance (by decide) h6 b_4_6
  have h8 : block 530 525 231 1220 4 0 128 = 2367445409 := advance (by decide) h7 b_4_7
  have h9 : block 530 525 231 1220 4 0 144 = 2597098881 := advance (by decide) h8 b_4_8
  have h10 : block 530 525 231 1220 4 0 160 = 2817979176 := advance (by decide) h9 b_4_9
  have h11 : block 530 525 231 1220 4 0 176 = 3028786437 := advance (by decide) h10 b_4_10
  have h12 : block 530 525 231 1220 4 0 192 = 3225766669 := advance (by decide) h11 b_4_11
  have h13 : block 530 525 231 1220 4 0 208 = 3402685589 := advance (by decide) h12 b_4_12
  have h14 : block 530 525 231 1220 4 0 224 = 3550818717 := advance (by decide) h13 b_4_13
  have h15 : block 530 525 231 1220 4 0 228 = 3582094699 := advance (by decide) h14 b_4_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (4 + r)) 1 = 3582094699 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (4 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (4 + r)) 1 = 3582094699 := advanceRow h0 row_4
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank4
