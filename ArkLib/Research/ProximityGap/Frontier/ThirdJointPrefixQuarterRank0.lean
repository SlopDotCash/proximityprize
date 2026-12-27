/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 0..0 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank0
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_0_0 : block 541 437 194 943 0 0 16 = 329471828 := by decide +kernel
private theorem b_0_1 : block 541 437 194 943 0 16 32 = 310648291 := by decide +kernel
private theorem b_0_2 : block 541 437 194 943 0 32 48 = 292355021 := by decide +kernel
private theorem b_0_3 : block 541 437 194 943 0 48 64 = 275617294 := by decide +kernel
private theorem b_0_4 : block 541 437 194 943 0 64 80 = 260555041 := by decide +kernel
private theorem b_0_5 : block 541 437 194 943 0 80 96 = 247746113 := by decide +kernel
private theorem b_0_6 : block 541 437 194 943 0 96 112 = 237477582 := by decide +kernel
private theorem b_0_7 : block 541 437 194 943 0 112 128 = 227345087 := by decide +kernel
private theorem b_0_8 : block 541 437 194 943 0 128 144 = 214635057 := by decide +kernel
private theorem b_0_9 : block 541 437 194 943 0 144 160 = 196899560 := by decide +kernel
private theorem b_0_10 : block 541 437 194 943 0 160 176 = 171673704 := by decide +kernel
private theorem b_0_11 : block 541 437 194 943 0 176 192 = 136469992 := by decide +kernel
private theorem b_0_12 : block 541 437 194 943 0 192 195 = 20697894 := by decide +kernel
private theorem row_0 : row 541 437 194 943 0 = 2921592464 := by
  rw [row_eq_block 541 437 194 943 0]
  have h0 : block 541 437 194 943 0 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 0 0 16 = 329471828 := advance (by decide) h0 b_0_0
  have h2 : block 541 437 194 943 0 0 32 = 640120119 := advance (by decide) h1 b_0_1
  have h3 : block 541 437 194 943 0 0 48 = 932475140 := advance (by decide) h2 b_0_2
  have h4 : block 541 437 194 943 0 0 64 = 1208092434 := advance (by decide) h3 b_0_3
  have h5 : block 541 437 194 943 0 0 80 = 1468647475 := advance (by decide) h4 b_0_4
  have h6 : block 541 437 194 943 0 0 96 = 1716393588 := advance (by decide) h5 b_0_5
  have h7 : block 541 437 194 943 0 0 112 = 1953871170 := advance (by decide) h6 b_0_6
  have h8 : block 541 437 194 943 0 0 128 = 2181216257 := advance (by decide) h7 b_0_7
  have h9 : block 541 437 194 943 0 0 144 = 2395851314 := advance (by decide) h8 b_0_8
  have h10 : block 541 437 194 943 0 0 160 = 2592750874 := advance (by decide) h9 b_0_9
  have h11 : block 541 437 194 943 0 0 176 = 2764424578 := advance (by decide) h10 b_0_10
  have h12 : block 541 437 194 943 0 0 192 = 2900894570 := advance (by decide) h11 b_0_11
  have h13 : block 541 437 194 943 0 0 195 = 2921592464 := advance (by decide) h12 b_0_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (0 + r)) 1 = 2921592464 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (0 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (0 + r)) 1 = 2921592464 := advanceRow h0 row_0
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank0
