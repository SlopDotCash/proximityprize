/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 13..13 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank13
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_13_0 : block 530 525 231 1220 13 0 16 = 342456912 := by decide +kernel
private theorem b_13_1 : block 530 525 231 1220 13 16 32 = 324343376 := by decide +kernel
private theorem b_13_2 : block 530 525 231 1220 13 32 48 = 306229900 := by decide +kernel
private theorem b_13_3 : block 530 525 231 1220 13 48 64 = 288180295 := by decide +kernel
private theorem b_13_4 : block 530 525 231 1220 13 64 80 = 270643897 := by decide +kernel
private theorem b_13_5 : block 530 525 231 1220 13 80 96 = 254368392 := by decide +kernel
private theorem b_13_6 : block 530 525 231 1220 13 96 112 = 240681030 := by decide +kernel
private theorem b_13_7 : block 530 525 231 1220 13 112 128 = 229925913 := by decide +kernel
private theorem b_13_8 : block 530 525 231 1220 13 128 144 = 220632544 := by decide +kernel
private theorem b_13_9 : block 530 525 231 1220 13 144 160 = 210421671 := by decide +kernel
private theorem b_13_10 : block 530 525 231 1220 13 160 176 = 196846557 := by decide +kernel
private theorem b_13_11 : block 530 525 231 1220 13 176 192 = 177453064 := by decide +kernel
private theorem b_13_12 : block 530 525 231 1220 13 192 208 = 149760904 := by decide +kernel
private theorem b_13_13 : block 530 525 231 1220 13 208 219 = 81391640 := by decide +kernel
private theorem row_13 : row 530 525 231 1220 13 = 3293336095 := by
  rw [row_eq_block 530 525 231 1220 13]
  have h0 : block 530 525 231 1220 13 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 13 0 16 = 342456912 := advance (by decide) h0 b_13_0
  have h2 : block 530 525 231 1220 13 0 32 = 666800288 := advance (by decide) h1 b_13_1
  have h3 : block 530 525 231 1220 13 0 48 = 973030188 := advance (by decide) h2 b_13_2
  have h4 : block 530 525 231 1220 13 0 64 = 1261210483 := advance (by decide) h3 b_13_3
  have h5 : block 530 525 231 1220 13 0 80 = 1531854380 := advance (by decide) h4 b_13_4
  have h6 : block 530 525 231 1220 13 0 96 = 1786222772 := advance (by decide) h5 b_13_5
  have h7 : block 530 525 231 1220 13 0 112 = 2026903802 := advance (by decide) h6 b_13_6
  have h8 : block 530 525 231 1220 13 0 128 = 2256829715 := advance (by decide) h7 b_13_7
  have h9 : block 530 525 231 1220 13 0 144 = 2477462259 := advance (by decide) h8 b_13_8
  have h10 : block 530 525 231 1220 13 0 160 = 2687883930 := advance (by decide) h9 b_13_9
  have h11 : block 530 525 231 1220 13 0 176 = 2884730487 := advance (by decide) h10 b_13_10
  have h12 : block 530 525 231 1220 13 0 192 = 3062183551 := advance (by decide) h11 b_13_11
  have h13 : block 530 525 231 1220 13 0 208 = 3211944455 := advance (by decide) h12 b_13_12
  have h14 : block 530 525 231 1220 13 0 219 = 3293336095 := advance (by decide) h13 b_13_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (13 + r)) 1 = 3293336095 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (13 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (13 + r)) 1 = 3293336095 := advanceRow h0 row_13
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank13
