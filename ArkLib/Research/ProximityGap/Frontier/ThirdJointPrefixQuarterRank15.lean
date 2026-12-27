/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 26..27 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank15
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_26_0 : block 541 437 194 943 26 0 16 = 290504530 := by decide +kernel
private theorem b_26_1 : block 541 437 194 943 26 16 32 = 275276327 := by decide +kernel
private theorem b_26_2 : block 541 437 194 943 26 32 48 = 260514079 := by decide +kernel
private theorem b_26_3 : block 541 437 194 943 26 48 64 = 246101522 := by decide +kernel
private theorem b_26_4 : block 541 437 194 943 26 64 80 = 231952285 := by decide +kernel
private theorem b_26_5 : block 541 437 194 943 26 80 96 = 218548717 := by decide +kernel
private theorem b_26_6 : block 541 437 194 943 26 96 112 = 202964552 := by decide +kernel
private theorem b_26_7 : block 541 437 194 943 26 112 128 = 181304079 := by decide +kernel
private theorem b_26_8 : block 541 437 194 943 26 128 144 = 151102081 := by decide +kernel
private theorem b_26_9 : block 541 437 194 943 26 144 160 = 109910840 := by decide +kernel
private theorem b_26_10 : block 541 437 194 943 26 160 169 = 38775060 := by decide +kernel
private theorem row_26 : row 541 437 194 943 26 = 2206954072 := by
  rw [row_eq_block 541 437 194 943 26]
  have h0 : block 541 437 194 943 26 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 26 0 16 = 290504530 := advance (by decide) h0 b_26_0
  have h2 : block 541 437 194 943 26 0 32 = 565780857 := advance (by decide) h1 b_26_1
  have h3 : block 541 437 194 943 26 0 48 = 826294936 := advance (by decide) h2 b_26_2
  have h4 : block 541 437 194 943 26 0 64 = 1072396458 := advance (by decide) h3 b_26_3
  have h5 : block 541 437 194 943 26 0 80 = 1304348743 := advance (by decide) h4 b_26_4
  have h6 : block 541 437 194 943 26 0 96 = 1522897460 := advance (by decide) h5 b_26_5
  have h7 : block 541 437 194 943 26 0 112 = 1725862012 := advance (by decide) h6 b_26_6
  have h8 : block 541 437 194 943 26 0 128 = 1907166091 := advance (by decide) h7 b_26_7
  have h9 : block 541 437 194 943 26 0 144 = 2058268172 := advance (by decide) h8 b_26_8
  have h10 : block 541 437 194 943 26 0 160 = 2168179012 := advance (by decide) h9 b_26_9
  have h11 : block 541 437 194 943 26 0 169 = 2206954072 := advance (by decide) h10 b_26_10
  exact h11
private theorem b_27_0 : block 541 437 194 943 27 0 16 = 289443268 := by decide +kernel
private theorem b_27_1 : block 541 437 194 943 27 16 32 = 274275481 := by decide +kernel
private theorem b_27_2 : block 541 437 194 943 27 32 48 = 259519035 := by decide +kernel
private theorem b_27_3 : block 541 437 194 943 27 48 64 = 245057668 := by decide +kernel
private theorem b_27_4 : block 541 437 194 943 27 64 80 = 230805307 := by decide +kernel
private theorem b_27_5 : block 541 437 194 943 27 80 96 = 217196493 := by decide +kernel
private theorem b_27_6 : block 541 437 194 943 27 96 112 = 201127016 := by decide +kernel
private theorem b_27_7 : block 541 437 194 943 27 112 128 = 178746671 := by decide +kernel
private theorem b_27_8 : block 541 437 194 943 27 128 144 = 147595425 := by decide +kernel
private theorem b_27_9 : block 541 437 194 943 27 144 160 = 105225560 := by decide +kernel
private theorem b_27_10 : block 541 437 194 943 27 160 168 = 32545084 := by decide +kernel
private theorem row_27 : row 541 437 194 943 27 = 2181537008 := by
  rw [row_eq_block 541 437 194 943 27]
  have h0 : block 541 437 194 943 27 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 27 0 16 = 289443268 := advance (by decide) h0 b_27_0
  have h2 : block 541 437 194 943 27 0 32 = 563718749 := advance (by decide) h1 b_27_1
  have h3 : block 541 437 194 943 27 0 48 = 823237784 := advance (by decide) h2 b_27_2
  have h4 : block 541 437 194 943 27 0 64 = 1068295452 := advance (by decide) h3 b_27_3
  have h5 : block 541 437 194 943 27 0 80 = 1299100759 := advance (by decide) h4 b_27_4
  have h6 : block 541 437 194 943 27 0 96 = 1516297252 := advance (by decide) h5 b_27_5
  have h7 : block 541 437 194 943 27 0 112 = 1717424268 := advance (by decide) h6 b_27_6
  have h8 : block 541 437 194 943 27 0 128 = 1896170939 := advance (by decide) h7 b_27_7
  have h9 : block 541 437 194 943 27 0 144 = 2043766364 := advance (by decide) h8 b_27_8
  have h10 : block 541 437 194 943 27 0 160 = 2148991924 := advance (by decide) h9 b_27_9
  have h11 : block 541 437 194 943 27 0 168 = 2181537008 := advance (by decide) h10 b_27_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (26 + r)) 2 = 4388491080 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (26 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (26 + r)) 1 = 2206954072 := advanceRow h0 row_26
  have h2 : sumTo (fun r => row 541 437 194 943 (26 + r)) 2 = 4388491080 := advanceRow h1 row_27
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank15
