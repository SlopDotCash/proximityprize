/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 6..6 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank6
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_6_0 : block 530 525 231 1220 6 0 16 = 354343920 := by decide +kernel
private theorem b_6_1 : block 530 525 231 1220 6 16 32 = 336230384 := by decide +kernel
private theorem b_6_2 : block 530 525 231 1220 6 32 48 = 318116848 := by decide +kernel
private theorem b_6_3 : block 530 525 231 1220 6 48 64 = 300006183 := by decide +kernel
private theorem b_6_4 : block 530 525 231 1220 6 64 80 = 282060169 := by decide +kernel
private theorem b_6_5 : block 530 525 231 1220 6 80 96 = 264859712 := by decide +kernel
private theorem b_6_6 : block 530 525 231 1220 6 96 112 = 249528919 := by decide +kernel
private theorem b_6_7 : block 530 525 231 1220 6 112 128 = 237298571 := by decide +kernel
private theorem b_6_8 : block 530 525 231 1220 6 128 144 = 227671968 := by decide +kernel
private theorem b_6_9 : block 530 525 231 1220 6 144 160 = 218722663 := by decide +kernel
private theorem b_6_10 : block 530 525 231 1220 6 160 176 = 208014749 := by decide +kernel
private theorem b_6_11 : block 530 525 231 1220 6 176 192 = 193094088 := by decide +kernel
private theorem b_6_12 : block 530 525 231 1220 6 192 208 = 171480392 := by decide +kernel
private theorem b_6_13 : block 530 525 231 1220 6 208 224 = 140683464 := by decide +kernel
private theorem b_6_14 : block 530 525 231 1220 6 224 226 = 14865756 := by decide +kernel
private theorem row_6 : row 530 525 231 1220 6 = 3516977786 := by
  rw [row_eq_block 530 525 231 1220 6]
  have h0 : block 530 525 231 1220 6 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 6 0 16 = 354343920 := advance (by decide) h0 b_6_0
  have h2 : block 530 525 231 1220 6 0 32 = 690574304 := advance (by decide) h1 b_6_1
  have h3 : block 530 525 231 1220 6 0 48 = 1008691152 := advance (by decide) h2 b_6_2
  have h4 : block 530 525 231 1220 6 0 64 = 1308697335 := advance (by decide) h3 b_6_3
  have h5 : block 530 525 231 1220 6 0 80 = 1590757504 := advance (by decide) h4 b_6_4
  have h6 : block 530 525 231 1220 6 0 96 = 1855617216 := advance (by decide) h5 b_6_5
  have h7 : block 530 525 231 1220 6 0 112 = 2105146135 := advance (by decide) h6 b_6_6
  have h8 : block 530 525 231 1220 6 0 128 = 2342444706 := advance (by decide) h7 b_6_7
  have h9 : block 530 525 231 1220 6 0 144 = 2570116674 := advance (by decide) h8 b_6_8
  have h10 : block 530 525 231 1220 6 0 160 = 2788839337 := advance (by decide) h9 b_6_9
  have h11 : block 530 525 231 1220 6 0 176 = 2996854086 := advance (by decide) h10 b_6_10
  have h12 : block 530 525 231 1220 6 0 192 = 3189948174 := advance (by decide) h11 b_6_11
  have h13 : block 530 525 231 1220 6 0 208 = 3361428566 := advance (by decide) h12 b_6_12
  have h14 : block 530 525 231 1220 6 0 224 = 3502112030 := advance (by decide) h13 b_6_13
  have h15 : block 530 525 231 1220 6 0 226 = 3516977786 := advance (by decide) h14 b_6_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (6 + r)) 1 = 3516977786 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (6 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (6 + r)) 1 = 3516977786 := advanceRow h0 row_6
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank6
