/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 22..23 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank13
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_22_0 : block 541 437 194 943 22 0 16 = 295025898 := by decide +kernel
private theorem b_22_1 : block 541 437 194 943 22 16 32 = 279453631 := by decide +kernel
private theorem b_22_2 : block 541 437 194 943 22 32 48 = 264565775 := by decide +kernel
private theorem b_22_3 : block 541 437 194 943 22 48 64 = 250246058 := by decide +kernel
private theorem b_22_4 : block 541 437 194 943 22 64 80 = 236406917 := by decide +kernel
private theorem b_22_5 : block 541 437 194 943 22 80 96 = 223663543 := by decide +kernel
private theorem b_22_6 : block 541 437 194 943 22 96 112 = 209805416 := by decide +kernel
private theorem b_22_7 : block 541 437 194 943 22 112 128 = 190819631 := by decide +kernel
private theorem b_22_8 : block 541 437 194 943 22 128 144 = 164209825 := by decide +kernel
private theorem b_22_9 : block 541 437 194 943 22 144 160 = 127528280 := by decide +kernel
private theorem b_22_10 : block 541 437 194 943 22 160 173 = 68033394 := by decide +kernel
private theorem row_22 : row 541 437 194 943 22 = 2309758368 := by
  rw [row_eq_block 541 437 194 943 22]
  have h0 : block 541 437 194 943 22 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 22 0 16 = 295025898 := advance (by decide) h0 b_22_0
  have h2 : block 541 437 194 943 22 0 32 = 574479529 := advance (by decide) h1 b_22_1
  have h3 : block 541 437 194 943 22 0 48 = 839045304 := advance (by decide) h2 b_22_2
  have h4 : block 541 437 194 943 22 0 64 = 1089291362 := advance (by decide) h3 b_22_3
  have h5 : block 541 437 194 943 22 0 80 = 1325698279 := advance (by decide) h4 b_22_4
  have h6 : block 541 437 194 943 22 0 96 = 1549361822 := advance (by decide) h5 b_22_5
  have h7 : block 541 437 194 943 22 0 112 = 1759167238 := advance (by decide) h6 b_22_6
  have h8 : block 541 437 194 943 22 0 128 = 1949986869 := advance (by decide) h7 b_22_7
  have h9 : block 541 437 194 943 22 0 144 = 2114196694 := advance (by decide) h8 b_22_8
  have h10 : block 541 437 194 943 22 0 160 = 2241724974 := advance (by decide) h9 b_22_9
  have h11 : block 541 437 194 943 22 0 173 = 2309758368 := advance (by decide) h10 b_22_10
  exact h11
private theorem b_23_0 : block 541 437 194 943 23 0 16 = 293851420 := by decide +kernel
private theorem b_23_1 : block 541 437 194 943 23 16 32 = 278380529 := by decide +kernel
private theorem b_23_2 : block 541 437 194 943 23 32 48 = 263539435 := by decide +kernel
private theorem b_23_3 : block 541 437 194 943 23 48 64 = 249211868 := by decide +kernel
private theorem b_23_4 : block 541 437 194 943 23 64 80 = 235310563 := by decide +kernel
private theorem b_23_5 : block 541 437 194 943 23 80 96 = 222425351 := by decide +kernel
private theorem b_23_6 : block 541 437 194 943 23 96 112 = 208168008 := by decide +kernel
private theorem b_23_7 : block 541 437 194 943 23 112 128 = 188544271 := by decide +kernel
private theorem b_23_8 : block 541 437 194 943 23 128 144 = 161067137 := by decide +kernel
private theorem b_23_9 : block 541 437 194 943 23 144 160 = 123288888 := by decide +kernel
private theorem b_23_10 : block 541 437 194 943 23 160 172 = 60088614 := by decide +kernel
private theorem row_23 : row 541 437 194 943 23 = 2283876084 := by
  rw [row_eq_block 541 437 194 943 23]
  have h0 : block 541 437 194 943 23 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 23 0 16 = 293851420 := advance (by decide) h0 b_23_0
  have h2 : block 541 437 194 943 23 0 32 = 572231949 := advance (by decide) h1 b_23_1
  have h3 : block 541 437 194 943 23 0 48 = 835771384 := advance (by decide) h2 b_23_2
  have h4 : block 541 437 194 943 23 0 64 = 1084983252 := advance (by decide) h3 b_23_3
  have h5 : block 541 437 194 943 23 0 80 = 1320293815 := advance (by decide) h4 b_23_4
  have h6 : block 541 437 194 943 23 0 96 = 1542719166 := advance (by decide) h5 b_23_5
  have h7 : block 541 437 194 943 23 0 112 = 1750887174 := advance (by decide) h6 b_23_6
  have h8 : block 541 437 194 943 23 0 128 = 1939431445 := advance (by decide) h7 b_23_7
  have h9 : block 541 437 194 943 23 0 144 = 2100498582 := advance (by decide) h8 b_23_8
  have h10 : block 541 437 194 943 23 0 160 = 2223787470 := advance (by decide) h9 b_23_9
  have h11 : block 541 437 194 943 23 0 172 = 2283876084 := advance (by decide) h10 b_23_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (22 + r)) 2 = 4593634452 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (22 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (22 + r)) 1 = 2309758368 := advanceRow h0 row_22
  have h2 : sumTo (fun r => row 541 437 194 943 (22 + r)) 2 = 4593634452 := advanceRow h1 row_23
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank13
