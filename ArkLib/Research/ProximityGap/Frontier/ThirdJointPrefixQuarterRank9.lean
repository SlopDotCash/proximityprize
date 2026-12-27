/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 14..15 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank9
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_14_0 : block 541 437 194 943 14 0 16 = 305674428 := by decide +kernel
private theorem b_14_1 : block 541 437 194 943 14 16 32 = 288922607 := by decide +kernel
private theorem b_14_2 : block 541 437 194 943 14 32 48 = 273292015 := by decide +kernel
private theorem b_14_3 : block 541 437 194 943 14 48 64 = 258666458 := by decide +kernel
private theorem b_14_4 : block 541 437 194 943 14 64 80 = 244955989 := by decide +kernel
private theorem b_14_5 : block 541 437 194 943 14 80 96 = 232847219 := by decide +kernel
private theorem b_14_6 : block 541 437 194 943 14 96 112 = 221415336 := by decide +kernel
private theorem b_14_7 : block 541 437 194 943 14 112 128 = 206795887 := by decide +kernel
private theorem b_14_8 : block 541 437 194 943 14 128 144 = 186387425 := by decide +kernel
private theorem b_14_9 : block 541 437 194 943 14 144 160 = 157742232 := by decide +kernel
private theorem b_14_10 : block 541 437 194 943 14 160 176 = 118395416 := by decide +kernel
private theorem b_14_11 : block 541 437 194 943 14 176 181 = 26912110 := by decide +kernel
private theorem row_14 : row 541 437 194 943 14 = 2522007122 := by
  rw [row_eq_block 541 437 194 943 14]
  have h0 : block 541 437 194 943 14 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 14 0 16 = 305674428 := advance (by decide) h0 b_14_0
  have h2 : block 541 437 194 943 14 0 32 = 594597035 := advance (by decide) h1 b_14_1
  have h3 : block 541 437 194 943 14 0 48 = 867889050 := advance (by decide) h2 b_14_2
  have h4 : block 541 437 194 943 14 0 64 = 1126555508 := advance (by decide) h3 b_14_3
  have h5 : block 541 437 194 943 14 0 80 = 1371511497 := advance (by decide) h4 b_14_4
  have h6 : block 541 437 194 943 14 0 96 = 1604358716 := advance (by decide) h5 b_14_5
  have h7 : block 541 437 194 943 14 0 112 = 1825774052 := advance (by decide) h6 b_14_6
  have h8 : block 541 437 194 943 14 0 128 = 2032569939 := advance (by decide) h7 b_14_7
  have h9 : block 541 437 194 943 14 0 144 = 2218957364 := advance (by decide) h8 b_14_8
  have h10 : block 541 437 194 943 14 0 160 = 2376699596 := advance (by decide) h9 b_14_9
  have h11 : block 541 437 194 943 14 0 176 = 2495095012 := advance (by decide) h10 b_14_10
  have h12 : block 541 437 194 943 14 0 181 = 2522007122 := advance (by decide) h11 b_14_11
  exact h12
private theorem b_15_0 : block 541 437 194 943 15 0 16 = 304209064 := by decide +kernel
private theorem b_15_1 : block 541 437 194 943 15 16 32 = 287640481 := by decide +kernel
private theorem b_15_2 : block 541 437 194 943 15 32 48 = 272138571 := by decide +kernel
private theorem b_15_3 : block 541 437 194 943 15 48 64 = 257587084 := by decide +kernel
private theorem b_15_4 : block 541 437 194 943 15 64 80 = 243896371 := by decide +kernel
private theorem b_15_5 : block 541 437 194 943 15 80 96 = 231753667 := by decide +kernel
private theorem b_15_6 : block 541 437 194 943 15 96 112 = 220092168 := by decide +kernel
private theorem b_15_7 : block 541 437 194 943 15 112 128 = 204998607 := by decide +kernel
private theorem b_15_8 : block 541 437 194 943 15 128 144 = 183886657 := by decide +kernel
private theorem b_15_9 : block 541 437 194 943 15 144 160 = 154308600 := by decide +kernel
private theorem b_15_10 : block 541 437 194 943 15 160 176 = 113799544 := by decide +kernel
private theorem b_15_11 : block 541 437 194 943 15 176 180 = 20602586 := by decide +kernel
private theorem row_15 : row 541 437 194 943 15 = 2494913400 := by
  rw [row_eq_block 541 437 194 943 15]
  have h0 : block 541 437 194 943 15 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 15 0 16 = 304209064 := advance (by decide) h0 b_15_0
  have h2 : block 541 437 194 943 15 0 32 = 591849545 := advance (by decide) h1 b_15_1
  have h3 : block 541 437 194 943 15 0 48 = 863988116 := advance (by decide) h2 b_15_2
  have h4 : block 541 437 194 943 15 0 64 = 1121575200 := advance (by decide) h3 b_15_3
  have h5 : block 541 437 194 943 15 0 80 = 1365471571 := advance (by decide) h4 b_15_4
  have h6 : block 541 437 194 943 15 0 96 = 1597225238 := advance (by decide) h5 b_15_5
  have h7 : block 541 437 194 943 15 0 112 = 1817317406 := advance (by decide) h6 b_15_6
  have h8 : block 541 437 194 943 15 0 128 = 2022316013 := advance (by decide) h7 b_15_7
  have h9 : block 541 437 194 943 15 0 144 = 2206202670 := advance (by decide) h8 b_15_8
  have h10 : block 541 437 194 943 15 0 160 = 2360511270 := advance (by decide) h9 b_15_9
  have h11 : block 541 437 194 943 15 0 176 = 2474310814 := advance (by decide) h10 b_15_10
  have h12 : block 541 437 194 943 15 0 180 = 2494913400 := advance (by decide) h11 b_15_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (14 + r)) 2 = 5016920522 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (14 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (14 + r)) 1 = 2522007122 := advanceRow h0 row_14
  have h2 : sumTo (fun r => row 541 437 194 943 (14 + r)) 2 = 5016920522 := advanceRow h1 row_15
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank9
