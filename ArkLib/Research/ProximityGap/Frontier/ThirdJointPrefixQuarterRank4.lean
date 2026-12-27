/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 4..5 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank4
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_4_0 : block 541 437 194 943 4 0 16 = 322407301 := by decide +kernel
private theorem b_4_1 : block 541 437 194 943 4 16 32 = 303732279 := by decide +kernel
private theorem b_4_2 : block 541 437 194 943 4 32 48 = 286254695 := by decide +kernel
private theorem b_4_3 : block 541 437 194 943 4 48 64 = 270325238 := by decide +kernel
private theorem b_4_4 : block 541 437 194 943 4 64 80 = 255854009 := by decide +kernel
private theorem b_4_5 : block 541 437 194 943 4 80 96 = 243457249 := by decide +kernel
private theorem b_4_6 : block 541 437 194 943 4 96 112 = 233225816 := by decide +kernel
private theorem b_4_7 : block 541 437 194 943 4 112 128 = 222221087 := by decide +kernel
private theorem b_4_8 : block 541 437 194 943 4 128 144 = 207721105 := by decide +kernel
private theorem b_4_9 : block 541 437 194 943 4 144 160 = 187278152 := by decide +kernel
private theorem b_4_10 : block 541 437 194 943 4 160 176 = 158427336 := by decide +kernel
private theorem b_4_11 : block 541 437 194 943 4 176 191 = 112668780 := by decide +kernel
private theorem row_4 : row 541 437 194 943 4 = 2803573047 := by
  rw [row_eq_block 541 437 194 943 4]
  have h0 : block 541 437 194 943 4 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 4 0 16 = 322407301 := advance (by decide) h0 b_4_0
  have h2 : block 541 437 194 943 4 0 32 = 626139580 := advance (by decide) h1 b_4_1
  have h3 : block 541 437 194 943 4 0 48 = 912394275 := advance (by decide) h2 b_4_2
  have h4 : block 541 437 194 943 4 0 64 = 1182719513 := advance (by decide) h3 b_4_3
  have h5 : block 541 437 194 943 4 0 80 = 1438573522 := advance (by decide) h4 b_4_4
  have h6 : block 541 437 194 943 4 0 96 = 1682030771 := advance (by decide) h5 b_4_5
  have h7 : block 541 437 194 943 4 0 112 = 1915256587 := advance (by decide) h6 b_4_6
  have h8 : block 541 437 194 943 4 0 128 = 2137477674 := advance (by decide) h7 b_4_7
  have h9 : block 541 437 194 943 4 0 144 = 2345198779 := advance (by decide) h8 b_4_8
  have h10 : block 541 437 194 943 4 0 160 = 2532476931 := advance (by decide) h9 b_4_9
  have h11 : block 541 437 194 943 4 0 176 = 2690904267 := advance (by decide) h10 b_4_10
  have h12 : block 541 437 194 943 4 0 191 = 2803573047 := advance (by decide) h11 b_4_11
  exact h12
private theorem b_5_0 : block 541 437 194 943 5 0 16 = 320640925 := by decide +kernel
private theorem b_5_1 : block 541 437 194 943 5 16 32 = 302070740 := by decide +kernel
private theorem b_5_2 : block 541 437 194 943 5 32 48 = 284821411 := by decide +kernel
private theorem b_5_3 : block 541 437 194 943 5 48 64 = 269068424 := by decide +kernel
private theorem b_5_4 : block 541 437 194 943 5 64 80 = 254719351 := by decide +kernel
private theorem b_5_5 : block 541 437 194 943 5 80 96 = 242399957 := by decide +kernel
private theorem b_5_6 : block 541 437 194 943 5 96 112 = 232134168 := by decide +kernel
private theorem b_5_7 : block 541 437 194 943 5 112 128 = 220860127 := by decide +kernel
private theorem b_5_8 : block 541 437 194 943 5 128 144 = 205861457 := by decide +kernel
private theorem b_5_9 : block 541 437 194 943 5 144 160 = 184690440 := by decide +kernel
private theorem b_5_10 : block 541 437 194 943 5 160 176 = 154882184 := by decide +kernel
private theorem b_5_11 : block 541 437 194 943 5 176 190 = 102385486 := by decide +kernel
private theorem row_5 : row 541 437 194 943 5 = 2774534670 := by
  rw [row_eq_block 541 437 194 943 5]
  have h0 : block 541 437 194 943 5 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 5 0 16 = 320640925 := advance (by decide) h0 b_5_0
  have h2 : block 541 437 194 943 5 0 32 = 622711665 := advance (by decide) h1 b_5_1
  have h3 : block 541 437 194 943 5 0 48 = 907533076 := advance (by decide) h2 b_5_2
  have h4 : block 541 437 194 943 5 0 64 = 1176601500 := advance (by decide) h3 b_5_3
  have h5 : block 541 437 194 943 5 0 80 = 1431320851 := advance (by decide) h4 b_5_4
  have h6 : block 541 437 194 943 5 0 96 = 1673720808 := advance (by decide) h5 b_5_5
  have h7 : block 541 437 194 943 5 0 112 = 1905854976 := advance (by decide) h6 b_5_6
  have h8 : block 541 437 194 943 5 0 128 = 2126715103 := advance (by decide) h7 b_5_7
  have h9 : block 541 437 194 943 5 0 144 = 2332576560 := advance (by decide) h8 b_5_8
  have h10 : block 541 437 194 943 5 0 160 = 2517267000 := advance (by decide) h9 b_5_9
  have h11 : block 541 437 194 943 5 0 176 = 2672149184 := advance (by decide) h10 b_5_10
  have h12 : block 541 437 194 943 5 0 190 = 2774534670 := advance (by decide) h11 b_5_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (4 + r)) 2 = 5578107717 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (4 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (4 + r)) 1 = 2803573047 := advanceRow h0 row_4
  have h2 : sumTo (fun r => row 541 437 194 943 (4 + r)) 2 = 5578107717 := advanceRow h1 row_5
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank4
