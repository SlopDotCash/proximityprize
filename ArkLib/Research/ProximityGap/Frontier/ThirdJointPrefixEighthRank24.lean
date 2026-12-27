/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 24..24 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank24
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_24_0 : block 530 525 231 1220 24 0 16 = 323777328 := by decide +kernel
private theorem b_24_1 : block 530 525 231 1220 24 16 32 = 305663897 := by decide +kernel
private theorem b_24_2 : block 530 525 231 1220 24 32 48 = 287621040 := by decide +kernel
private theorem b_24_3 : block 530 525 231 1220 24 48 64 = 270126628 := by decide +kernel
private theorem b_24_4 : block 530 525 231 1220 24 64 80 = 254110764 := by decide +kernel
private theorem b_24_5 : block 530 525 231 1220 24 80 96 = 240098901 := by decide +kernel
private theorem b_24_6 : block 530 525 231 1220 24 96 112 = 228647383 := by decide +kernel
private theorem b_24_7 : block 530 525 231 1220 24 112 128 = 218840729 := by decide +kernel
private theorem b_24_8 : block 530 525 231 1220 24 128 144 = 208060512 := by decide +kernel
private theorem b_24_9 : block 530 525 231 1220 24 144 160 = 193839655 := by decide +kernel
private theorem b_24_10 : block 530 525 231 1220 24 160 176 = 173731421 := by decide +kernel
private theorem b_24_11 : block 530 525 231 1220 24 176 192 = 145281672 := by decide +kernel
private theorem b_24_12 : block 530 525 231 1220 24 192 208 = 106010120 := by decide +kernel
private theorem row_24 : row 530 525 231 1220 24 = 2955810050 := by
  rw [row_eq_block 530 525 231 1220 24]
  have h0 : block 530 525 231 1220 24 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 24 0 16 = 323777328 := advance (by decide) h0 b_24_0
  have h2 : block 530 525 231 1220 24 0 32 = 629441225 := advance (by decide) h1 b_24_1
  have h3 : block 530 525 231 1220 24 0 48 = 917062265 := advance (by decide) h2 b_24_2
  have h4 : block 530 525 231 1220 24 0 64 = 1187188893 := advance (by decide) h3 b_24_3
  have h5 : block 530 525 231 1220 24 0 80 = 1441299657 := advance (by decide) h4 b_24_4
  have h6 : block 530 525 231 1220 24 0 96 = 1681398558 := advance (by decide) h5 b_24_5
  have h7 : block 530 525 231 1220 24 0 112 = 1910045941 := advance (by decide) h6 b_24_6
  have h8 : block 530 525 231 1220 24 0 128 = 2128886670 := advance (by decide) h7 b_24_7
  have h9 : block 530 525 231 1220 24 0 144 = 2336947182 := advance (by decide) h8 b_24_8
  have h10 : block 530 525 231 1220 24 0 160 = 2530786837 := advance (by decide) h9 b_24_9
  have h11 : block 530 525 231 1220 24 0 176 = 2704518258 := advance (by decide) h10 b_24_10
  have h12 : block 530 525 231 1220 24 0 192 = 2849799930 := advance (by decide) h11 b_24_11
  have h13 : block 530 525 231 1220 24 0 208 = 2955810050 := advance (by decide) h12 b_24_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (24 + r)) 1 = 2955810050 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (24 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (24 + r)) 1 = 2955810050 := advanceRow h0 row_24
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank24
