/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 3..3 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank3
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_3_0 : block 541 437 194 943 3 0 16 = 324173778 := by decide +kernel
private theorem b_3_1 : block 541 437 194 943 3 16 32 = 305428437 := by decide +kernel
private theorem b_3_2 : block 541 437 194 943 3 32 48 = 287723355 := by decide +kernel
private theorem b_3_3 : block 541 437 194 943 3 48 64 = 271607188 := by decide +kernel
private theorem b_3_4 : block 541 437 194 943 3 64 80 = 257003563 := by decide +kernel
private theorem b_3_5 : block 541 437 194 943 3 80 96 = 244519121 := by decide +kernel
private theorem b_3_6 : block 541 437 194 943 3 96 112 = 234304168 := by decide +kernel
private theorem b_3_7 : block 541 437 194 943 3 112 128 = 223548271 := by decide +kernel
private theorem b_3_8 : block 541 437 194 943 3 128 144 = 209526497 := by decide +kernel
private theorem b_3_9 : block 541 437 194 943 3 144 160 = 189791128 := by decide +kernel
private theorem b_3_10 : block 541 437 194 943 3 160 176 = 161877272 := by decide +kernel
private theorem b_3_11 : block 541 437 194 943 3 176 192 = 123297432 := by decide +kernel
private theorem row_3 : row 541 437 194 943 3 = 2832800210 := by
  rw [row_eq_block 541 437 194 943 3]
  have h0 : block 541 437 194 943 3 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 3 0 16 = 324173778 := advance (by decide) h0 b_3_0
  have h2 : block 541 437 194 943 3 0 32 = 629602215 := advance (by decide) h1 b_3_1
  have h3 : block 541 437 194 943 3 0 48 = 917325570 := advance (by decide) h2 b_3_2
  have h4 : block 541 437 194 943 3 0 64 = 1188932758 := advance (by decide) h3 b_3_3
  have h5 : block 541 437 194 943 3 0 80 = 1445936321 := advance (by decide) h4 b_3_4
  have h6 : block 541 437 194 943 3 0 96 = 1690455442 := advance (by decide) h5 b_3_5
  have h7 : block 541 437 194 943 3 0 112 = 1924759610 := advance (by decide) h6 b_3_6
  have h8 : block 541 437 194 943 3 0 128 = 2148307881 := advance (by decide) h7 b_3_7
  have h9 : block 541 437 194 943 3 0 144 = 2357834378 := advance (by decide) h8 b_3_8
  have h10 : block 541 437 194 943 3 0 160 = 2547625506 := advance (by decide) h9 b_3_9
  have h11 : block 541 437 194 943 3 0 176 = 2709502778 := advance (by decide) h10 b_3_10
  have h12 : block 541 437 194 943 3 0 192 = 2832800210 := advance (by decide) h11 b_3_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (3 + r)) 1 = 2832800210 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (3 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (3 + r)) 1 = 2832800210 := advanceRow h0 row_3
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank3
