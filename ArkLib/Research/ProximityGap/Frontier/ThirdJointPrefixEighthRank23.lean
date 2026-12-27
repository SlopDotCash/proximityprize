/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 23..23 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank23
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_23_0 : block 530 525 231 1220 23 0 16 = 325475472 := by decide +kernel
private theorem b_23_1 : block 530 525 231 1220 23 16 32 = 307361950 := by decide +kernel
private theorem b_23_2 : block 530 525 231 1220 23 32 48 = 289300256 := by decide +kernel
private theorem b_23_3 : block 530 525 231 1220 23 48 64 = 271715519 := by decide +kernel
private theorem b_23_4 : block 530 525 231 1220 23 64 80 = 255481002 := by decide +kernel
private theorem b_23_5 : block 530 525 231 1220 23 80 96 = 241272211 := by decide +kernel
private theorem b_23_6 : block 530 525 231 1220 23 96 112 = 229671983 := by decide +kernel
private theorem b_23_7 : block 530 525 231 1220 23 112 128 = 219873113 := by decide +kernel
private theorem b_23_8 : block 530 525 231 1220 23 128 144 = 209330464 := by decide +kernel
private theorem b_23_9 : block 530 525 231 1220 23 144 160 = 195576551 := by decide +kernel
private theorem b_23_10 : block 530 525 231 1220 23 160 176 = 176164637 := by decide +kernel
private theorem b_23_11 : block 530 525 231 1220 23 176 192 = 148640584 := by decide +kernel
private theorem b_23_12 : block 530 525 231 1220 23 192 208 = 110524104 := by decide +kernel
private theorem b_23_13 : block 530 525 231 1220 23 208 209 = 5356855 := by decide +kernel
private theorem row_23 : row 530 525 231 1220 23 = 2985744701 := by
  rw [row_eq_block 530 525 231 1220 23]
  have h0 : block 530 525 231 1220 23 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 23 0 16 = 325475472 := advance (by decide) h0 b_23_0
  have h2 : block 530 525 231 1220 23 0 32 = 632837422 := advance (by decide) h1 b_23_1
  have h3 : block 530 525 231 1220 23 0 48 = 922137678 := advance (by decide) h2 b_23_2
  have h4 : block 530 525 231 1220 23 0 64 = 1193853197 := advance (by decide) h3 b_23_3
  have h5 : block 530 525 231 1220 23 0 80 = 1449334199 := advance (by decide) h4 b_23_4
  have h6 : block 530 525 231 1220 23 0 96 = 1690606410 := advance (by decide) h5 b_23_5
  have h7 : block 530 525 231 1220 23 0 112 = 1920278393 := advance (by decide) h6 b_23_6
  have h8 : block 530 525 231 1220 23 0 128 = 2140151506 := advance (by decide) h7 b_23_7
  have h9 : block 530 525 231 1220 23 0 144 = 2349481970 := advance (by decide) h8 b_23_8
  have h10 : block 530 525 231 1220 23 0 160 = 2545058521 := advance (by decide) h9 b_23_9
  have h11 : block 530 525 231 1220 23 0 176 = 2721223158 := advance (by decide) h10 b_23_10
  have h12 : block 530 525 231 1220 23 0 192 = 2869863742 := advance (by decide) h11 b_23_11
  have h13 : block 530 525 231 1220 23 0 208 = 2980387846 := advance (by decide) h12 b_23_12
  have h14 : block 530 525 231 1220 23 0 209 = 2985744701 := advance (by decide) h13 b_23_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (23 + r)) 1 = 2985744701 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (23 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (23 + r)) 1 = 2985744701 := advanceRow h0 row_23
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank23
