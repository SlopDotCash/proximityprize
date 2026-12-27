/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 22..22 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank22
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_22_0 : block 530 525 231 1220 22 0 16 = 327173616 := by decide +kernel
private theorem b_22_1 : block 530 525 231 1220 22 16 32 = 309060080 := by decide +kernel
private theorem b_22_2 : block 530 525 231 1220 22 32 48 = 290983504 := by decide +kernel
private theorem b_22_3 : block 530 525 231 1220 22 48 64 = 273322656 := by decide +kernel
private theorem b_22_4 : block 530 525 231 1220 22 64 80 = 256882664 := by decide +kernel
private theorem b_22_5 : block 530 525 231 1220 22 80 96 = 242466705 := by decide +kernel
private theorem b_22_6 : block 530 525 231 1220 22 96 112 = 230705892 := by decide +kernel
private theorem b_22_7 : block 530 525 231 1220 22 112 128 = 220895193 := by decide +kernel
private theorem b_22_8 : block 530 525 231 1220 22 128 144 = 210569632 := by decide +kernel
private theorem b_22_9 : block 530 525 231 1220 22 144 160 = 197262183 := by decide +kernel
private theorem b_22_10 : block 530 525 231 1220 22 160 176 = 178526109 := by decide +kernel
private theorem b_22_11 : block 530 525 231 1220 22 176 192 = 151907272 := by decide +kernel
private theorem b_22_12 : block 530 525 231 1220 22 192 208 = 114925384 := by decide +kernel
private theorem b_22_13 : block 530 525 231 1220 22 208 210 = 11152364 := by decide +kernel
private theorem row_22 : row 530 525 231 1220 22 = 3015833254 := by
  rw [row_eq_block 530 525 231 1220 22]
  have h0 : block 530 525 231 1220 22 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 22 0 16 = 327173616 := advance (by decide) h0 b_22_0
  have h2 : block 530 525 231 1220 22 0 32 = 636233696 := advance (by decide) h1 b_22_1
  have h3 : block 530 525 231 1220 22 0 48 = 927217200 := advance (by decide) h2 b_22_2
  have h4 : block 530 525 231 1220 22 0 64 = 1200539856 := advance (by decide) h3 b_22_3
  have h5 : block 530 525 231 1220 22 0 80 = 1457422520 := advance (by decide) h4 b_22_4
  have h6 : block 530 525 231 1220 22 0 96 = 1699889225 := advance (by decide) h5 b_22_5
  have h7 : block 530 525 231 1220 22 0 112 = 1930595117 := advance (by decide) h6 b_22_6
  have h8 : block 530 525 231 1220 22 0 128 = 2151490310 := advance (by decide) h7 b_22_7
  have h9 : block 530 525 231 1220 22 0 144 = 2362059942 := advance (by decide) h8 b_22_8
  have h10 : block 530 525 231 1220 22 0 160 = 2559322125 := advance (by decide) h9 b_22_9
  have h11 : block 530 525 231 1220 22 0 176 = 2737848234 := advance (by decide) h10 b_22_10
  have h12 : block 530 525 231 1220 22 0 192 = 2889755506 := advance (by decide) h11 b_22_11
  have h13 : block 530 525 231 1220 22 0 208 = 3004680890 := advance (by decide) h12 b_22_12
  have h14 : block 530 525 231 1220 22 0 210 = 3015833254 := advance (by decide) h13 b_22_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (22 + r)) 1 = 3015833254 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (22 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (22 + r)) 1 = 3015833254 := advanceRow h0 row_22
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank22
