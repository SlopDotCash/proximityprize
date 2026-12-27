/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 2..2 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank2
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_2_0 : block 541 437 194 943 2 0 16 = 325940130 := by decide +kernel
private theorem b_2_1 : block 541 437 194 943 2 16 32 = 307151653 := by decide +kernel
private theorem b_2_2 : block 541 437 194 943 2 32 48 = 289228735 := by decide +kernel
private theorem b_2_3 : block 541 437 194 943 2 48 64 = 272915618 := by decide +kernel
private theorem b_2_4 : block 541 437 194 943 2 64 80 = 258169357 := by decide +kernel
private theorem b_2_5 : block 541 437 194 943 2 80 96 = 245586993 := by decide +kernel
private theorem b_2_6 : block 541 437 194 943 2 96 112 = 235371016 := by decide +kernel
private theorem b_2_7 : block 541 437 194 943 2 112 128 = 224843471 := by decide +kernel
private theorem b_2_8 : block 541 437 194 943 2 128 144 = 211279425 := by decide +kernel
private theorem b_2_9 : block 541 437 194 943 2 144 160 = 192231160 := by decide +kernel
private theorem b_2_10 : block 541 437 194 943 2 160 176 = 165233784 := by decide +kernel
private theorem b_2_11 : block 541 437 194 943 2 176 192 = 127799800 := by decide +kernel
private theorem b_2_12 : block 541 437 194 943 2 192 193 = 6462800 := by decide +kernel
private theorem row_2 : row 541 437 194 943 2 = 2862213942 := by
  rw [row_eq_block 541 437 194 943 2]
  have h0 : block 541 437 194 943 2 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 2 0 16 = 325940130 := advance (by decide) h0 b_2_0
  have h2 : block 541 437 194 943 2 0 32 = 633091783 := advance (by decide) h1 b_2_1
  have h3 : block 541 437 194 943 2 0 48 = 922320518 := advance (by decide) h2 b_2_2
  have h4 : block 541 437 194 943 2 0 64 = 1195236136 := advance (by decide) h3 b_2_3
  have h5 : block 541 437 194 943 2 0 80 = 1453405493 := advance (by decide) h4 b_2_4
  have h6 : block 541 437 194 943 2 0 96 = 1698992486 := advance (by decide) h5 b_2_5
  have h7 : block 541 437 194 943 2 0 112 = 1934363502 := advance (by decide) h6 b_2_6
  have h8 : block 541 437 194 943 2 0 128 = 2159206973 := advance (by decide) h7 b_2_7
  have h9 : block 541 437 194 943 2 0 144 = 2370486398 := advance (by decide) h8 b_2_8
  have h10 : block 541 437 194 943 2 0 160 = 2562717558 := advance (by decide) h9 b_2_9
  have h11 : block 541 437 194 943 2 0 176 = 2727951342 := advance (by decide) h10 b_2_10
  have h12 : block 541 437 194 943 2 0 192 = 2855751142 := advance (by decide) h11 b_2_11
  have h13 : block 541 437 194 943 2 0 193 = 2862213942 := advance (by decide) h12 b_2_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (2 + r)) 1 = 2862213942 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (2 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (2 + r)) 1 = 2862213942 := advanceRow h0 row_2
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank2
