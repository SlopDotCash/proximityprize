/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 1..1 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank1
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_1_0 : block 541 437 194 943 1 0 16 = 327706186 := by decide +kernel
private theorem b_1_1 : block 541 437 194 943 1 16 32 = 308894221 := by decide +kernel
private theorem b_1_2 : block 541 437 194 943 1 32 48 = 290772178 := by decide +kernel
private theorem b_1_3 : block 541 437 194 943 1 48 64 = 274251872 := by decide +kernel
private theorem b_1_4 : block 541 437 194 943 1 64 80 = 259352735 := by decide +kernel
private theorem b_1_5 : block 541 437 194 943 1 80 96 = 246662209 := by decide +kernel
private theorem b_1_6 : block 541 437 194 943 1 96 112 = 236428210 := by decide +kernel
private theorem b_1_7 : block 541 437 194 943 1 112 128 = 226108479 := by decide +kernel
private theorem b_1_8 : block 541 437 194 943 1 128 144 = 212981681 := by decide +kernel
private theorem b_1_9 : block 541 437 194 943 1 144 160 = 194600040 := by decide +kernel
private theorem b_1_10 : block 541 437 194 943 1 160 176 = 168498664 := by decide +kernel
private theorem b_1_11 : block 541 437 194 943 1 176 192 = 132190056 := by decide +kernel
private theorem b_1_12 : block 541 437 194 943 1 192 194 = 13365540 := by decide +kernel
private theorem row_1 : row 541 437 194 943 1 = 2891812071 := by
  rw [row_eq_block 541 437 194 943 1]
  have h0 : block 541 437 194 943 1 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 1 0 16 = 327706186 := advance (by decide) h0 b_1_0
  have h2 : block 541 437 194 943 1 0 32 = 636600407 := advance (by decide) h1 b_1_1
  have h3 : block 541 437 194 943 1 0 48 = 927372585 := advance (by decide) h2 b_1_2
  have h4 : block 541 437 194 943 1 0 64 = 1201624457 := advance (by decide) h3 b_1_3
  have h5 : block 541 437 194 943 1 0 80 = 1460977192 := advance (by decide) h4 b_1_4
  have h6 : block 541 437 194 943 1 0 96 = 1707639401 := advance (by decide) h5 b_1_5
  have h7 : block 541 437 194 943 1 0 112 = 1944067611 := advance (by decide) h6 b_1_6
  have h8 : block 541 437 194 943 1 0 128 = 2170176090 := advance (by decide) h7 b_1_7
  have h9 : block 541 437 194 943 1 0 144 = 2383157771 := advance (by decide) h8 b_1_8
  have h10 : block 541 437 194 943 1 0 160 = 2577757811 := advance (by decide) h9 b_1_9
  have h11 : block 541 437 194 943 1 0 176 = 2746256475 := advance (by decide) h10 b_1_10
  have h12 : block 541 437 194 943 1 0 192 = 2878446531 := advance (by decide) h11 b_1_11
  have h13 : block 541 437 194 943 1 0 194 = 2891812071 := advance (by decide) h12 b_1_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (1 + r)) 1 = 2891812071 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (1 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (1 + r)) 1 = 2891812071 := advanceRow h0 row_1
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank1
