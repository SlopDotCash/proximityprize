/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 8..8 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank8
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_8_0 : block 530 525 231 1220 8 0 16 = 350947632 := by decide +kernel
private theorem b_8_1 : block 530 525 231 1220 8 16 32 = 332834096 := by decide +kernel
private theorem b_8_2 : block 530 525 231 1220 8 32 48 = 314720560 := by decide +kernel
private theorem b_8_3 : block 530 525 231 1220 8 48 64 = 296616160 := by decide +kernel
private theorem b_8_4 : block 530 525 231 1220 8 64 80 = 278757097 := by decide +kernel
private theorem b_8_5 : block 530 525 231 1220 8 80 96 = 261780352 := by decide +kernel
private theorem b_8_6 : block 530 525 231 1220 8 96 112 = 246899511 := by decide +kernel
private theorem b_8_7 : block 530 525 231 1220 8 112 128 = 235123547 := by decide +kernel
private theorem b_8_8 : block 530 525 231 1220 8 128 144 = 225689184 := by decide +kernel
private theorem b_8_9 : block 530 525 231 1220 8 144 160 = 216481831 := by decide +kernel
private theorem b_8_10 : block 530 525 231 1220 8 160 176 = 205057117 := by decide +kernel
private theorem b_8_11 : block 530 525 231 1220 8 176 192 = 188960904 := by decide +kernel
private theorem b_8_12 : block 530 525 231 1220 8 192 208 = 165712904 := by decide +kernel
private theorem b_8_13 : block 530 525 231 1220 8 208 224 = 132822920 := by decide +kernel
private theorem row_8 : row 530 525 231 1220 8 = 3452403815 := by
  rw [row_eq_block 530 525 231 1220 8]
  have h0 : block 530 525 231 1220 8 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 8 0 16 = 350947632 := advance (by decide) h0 b_8_0
  have h2 : block 530 525 231 1220 8 0 32 = 683781728 := advance (by decide) h1 b_8_1
  have h3 : block 530 525 231 1220 8 0 48 = 998502288 := advance (by decide) h2 b_8_2
  have h4 : block 530 525 231 1220 8 0 64 = 1295118448 := advance (by decide) h3 b_8_3
  have h5 : block 530 525 231 1220 8 0 80 = 1573875545 := advance (by decide) h4 b_8_4
  have h6 : block 530 525 231 1220 8 0 96 = 1835655897 := advance (by decide) h5 b_8_5
  have h7 : block 530 525 231 1220 8 0 112 = 2082555408 := advance (by decide) h6 b_8_6
  have h8 : block 530 525 231 1220 8 0 128 = 2317678955 := advance (by decide) h7 b_8_7
  have h9 : block 530 525 231 1220 8 0 144 = 2543368139 := advance (by decide) h8 b_8_8
  have h10 : block 530 525 231 1220 8 0 160 = 2759849970 := advance (by decide) h9 b_8_9
  have h11 : block 530 525 231 1220 8 0 176 = 2964907087 := advance (by decide) h10 b_8_10
  have h12 : block 530 525 231 1220 8 0 192 = 3153867991 := advance (by decide) h11 b_8_11
  have h13 : block 530 525 231 1220 8 0 208 = 3319580895 := advance (by decide) h12 b_8_12
  have h14 : block 530 525 231 1220 8 0 224 = 3452403815 := advance (by decide) h13 b_8_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (8 + r)) 1 = 3452403815 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (8 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (8 + r)) 1 = 3452403815 := advanceRow h0 row_8
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank8
