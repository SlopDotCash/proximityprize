/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 8..9 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank6
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_8_0 : block 541 437 194 943 8 0 16 = 315374590 := by decide +kernel
private theorem b_8_1 : block 541 437 194 943 8 16 32 = 297338089 := by decide +kernel
private theorem b_8_2 : block 541 437 194 943 8 32 48 = 280720375 := by decide +kernel
private theorem b_8_3 : block 541 437 194 943 8 48 64 = 265435358 := by decide +kernel
private theorem b_8_4 : block 541 437 194 943 8 64 80 = 251391313 := by decide +kernel
private theorem b_8_5 : block 541 437 194 943 8 80 96 = 239241091 := by decide +kernel
private theorem b_8_6 : block 541 437 194 943 8 96 112 = 228761528 := by decide +kernel
private theorem b_8_7 : block 541 437 194 943 8 112 128 = 216556671 := by decide +kernel
private theorem b_8_8 : block 541 437 194 943 8 128 144 = 199939057 := by decide +kernel
private theorem b_8_9 : block 541 437 194 943 8 144 160 = 176460968 := by decide +kernel
private theorem b_8_10 : block 541 437 194 943 8 160 176 = 143657512 := by decide +kernel
private theorem b_8_11 : block 541 437 194 943 8 176 187 = 73698482 := by decide +kernel
private theorem row_8 : row 541 437 194 943 8 = 2688575034 := by
  rw [row_eq_block 541 437 194 943 8]
  have h0 : block 541 437 194 943 8 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 8 0 16 = 315374590 := advance (by decide) h0 b_8_0
  have h2 : block 541 437 194 943 8 0 32 = 612712679 := advance (by decide) h1 b_8_1
  have h3 : block 541 437 194 943 8 0 48 = 893433054 := advance (by decide) h2 b_8_2
  have h4 : block 541 437 194 943 8 0 64 = 1158868412 := advance (by decide) h3 b_8_3
  have h5 : block 541 437 194 943 8 0 80 = 1410259725 := advance (by decide) h4 b_8_4
  have h6 : block 541 437 194 943 8 0 96 = 1649500816 := advance (by decide) h5 b_8_5
  have h7 : block 541 437 194 943 8 0 112 = 1878262344 := advance (by decide) h6 b_8_6
  have h8 : block 541 437 194 943 8 0 128 = 2094819015 := advance (by decide) h7 b_8_7
  have h9 : block 541 437 194 943 8 0 144 = 2294758072 := advance (by decide) h8 b_8_8
  have h10 : block 541 437 194 943 8 0 160 = 2471219040 := advance (by decide) h9 b_8_9
  have h11 : block 541 437 194 943 8 0 176 = 2614876552 := advance (by decide) h10 b_8_10
  have h12 : block 541 437 194 943 8 0 187 = 2688575034 := advance (by decide) h11 b_8_11
  exact h12
private theorem b_9_0 : block 541 437 194 943 9 0 16 = 313656860 := by decide +kernel
private theorem b_9_1 : block 541 437 194 943 9 16 32 = 295842756 := by decide +kernel
private theorem b_9_2 : block 541 437 194 943 9 32 48 = 279415155 := by decide +kernel
private theorem b_9_3 : block 541 437 194 943 9 48 64 = 264265648 := by decide +kernel
private theorem b_9_4 : block 541 437 194 943 9 64 80 = 250302799 := by decide +kernel
private theorem b_9_5 : block 541 437 194 943 9 80 96 = 238187559 := by decide +kernel
private theorem b_9_6 : block 541 437 194 943 9 96 112 = 227598776 := by decide +kernel
private theorem b_9_7 : block 541 437 194 943 9 112 128 = 215042687 := by decide +kernel
private theorem b_9_8 : block 541 437 194 943 9 128 144 = 197844465 := by decide +kernel
private theorem b_9_9 : block 541 437 194 943 9 144 160 = 173556392 := by decide +kernel
private theorem b_9_10 : block 541 437 194 943 9 160 176 = 139713576 := by decide +kernel
private theorem b_9_11 : block 541 437 194 943 9 176 186 = 64888120 := by decide +kernel
private theorem row_9 : row 541 437 194 943 9 = 2660314793 := by
  rw [row_eq_block 541 437 194 943 9]
  have h0 : block 541 437 194 943 9 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 9 0 16 = 313656860 := advance (by decide) h0 b_9_0
  have h2 : block 541 437 194 943 9 0 32 = 609499616 := advance (by decide) h1 b_9_1
  have h3 : block 541 437 194 943 9 0 48 = 888914771 := advance (by decide) h2 b_9_2
  have h4 : block 541 437 194 943 9 0 64 = 1153180419 := advance (by decide) h3 b_9_3
  have h5 : block 541 437 194 943 9 0 80 = 1403483218 := advance (by decide) h4 b_9_4
  have h6 : block 541 437 194 943 9 0 96 = 1641670777 := advance (by decide) h5 b_9_5
  have h7 : block 541 437 194 943 9 0 112 = 1869269553 := advance (by decide) h6 b_9_6
  have h8 : block 541 437 194 943 9 0 128 = 2084312240 := advance (by decide) h7 b_9_7
  have h9 : block 541 437 194 943 9 0 144 = 2282156705 := advance (by decide) h8 b_9_8
  have h10 : block 541 437 194 943 9 0 160 = 2455713097 := advance (by decide) h9 b_9_9
  have h11 : block 541 437 194 943 9 0 176 = 2595426673 := advance (by decide) h10 b_9_10
  have h12 : block 541 437 194 943 9 0 186 = 2660314793 := advance (by decide) h11 b_9_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (8 + r)) 2 = 5348889827 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (8 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (8 + r)) 1 = 2688575034 := advanceRow h0 row_8
  have h2 : sumTo (fun r => row 541 437 194 943 (8 + r)) 2 = 5348889827 := advanceRow h1 row_9
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank6
