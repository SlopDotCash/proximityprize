/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 10..11 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank7
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_10_0 : block 541 437 194 943 10 0 16 = 311972478 := by decide +kernel
private theorem b_10_1 : block 541 437 194 943 10 16 32 = 294386311 := by decide +kernel
private theorem b_10_2 : block 541 437 194 943 10 32 48 = 278138591 := by decide +kernel
private theorem b_10_3 : block 541 437 194 943 10 48 64 = 263114354 := by decide +kernel
private theorem b_10_4 : block 541 437 194 943 10 64 80 = 249222461 := by decide +kernel
private theorem b_10_5 : block 541 437 194 943 10 80 96 = 237131237 := by decide +kernel
private theorem b_10_6 : block 541 437 194 943 10 96 112 = 226413768 := by decide +kernel
private theorem b_10_7 : block 541 437 194 943 10 112 128 = 213485967 := by decide +kernel
private theorem b_10_8 : block 541 437 194 943 10 128 144 = 195686657 := by decide +kernel
private theorem b_10_9 : block 541 437 194 943 10 144 160 = 170568120 := by decide +kernel
private theorem b_10_10 : block 541 437 194 943 10 160 176 = 135665464 := by decide +kernel
private theorem b_10_11 : block 541 437 194 943 10 176 185 = 56469636 := by decide +kernel
private theorem row_10 : row 541 437 194 943 10 = 2632255044 := by
  rw [row_eq_block 541 437 194 943 10]
  have h0 : block 541 437 194 943 10 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 10 0 16 = 311972478 := advance (by decide) h0 b_10_0
  have h2 : block 541 437 194 943 10 0 32 = 606358789 := advance (by decide) h1 b_10_1
  have h3 : block 541 437 194 943 10 0 48 = 884497380 := advance (by decide) h2 b_10_2
  have h4 : block 541 437 194 943 10 0 64 = 1147611734 := advance (by decide) h3 b_10_3
  have h5 : block 541 437 194 943 10 0 80 = 1396834195 := advance (by decide) h4 b_10_4
  have h6 : block 541 437 194 943 10 0 96 = 1633965432 := advance (by decide) h5 b_10_5
  have h7 : block 541 437 194 943 10 0 112 = 1860379200 := advance (by decide) h6 b_10_6
  have h8 : block 541 437 194 943 10 0 128 = 2073865167 := advance (by decide) h7 b_10_7
  have h9 : block 541 437 194 943 10 0 144 = 2269551824 := advance (by decide) h8 b_10_8
  have h10 : block 541 437 194 943 10 0 160 = 2440119944 := advance (by decide) h9 b_10_9
  have h11 : block 541 437 194 943 10 0 176 = 2575785408 := advance (by decide) h10 b_10_10
  have h12 : block 541 437 194 943 10 0 185 = 2632255044 := advance (by decide) h11 b_10_11
  exact h12
private theorem b_11_0 : block 541 437 194 943 11 0 16 = 310330004 := by decide +kernel
private theorem b_11_1 : block 541 437 194 943 11 16 32 = 292967417 := by decide +kernel
private theorem b_11_2 : block 541 437 194 943 11 32 48 = 276889339 := by decide +kernel
private theorem b_11_3 : block 541 437 194 943 11 48 64 = 261980132 := by decide +kernel
private theorem b_11_4 : block 541 437 194 943 11 64 80 = 248148955 := by decide +kernel
private theorem b_11_5 : block 541 437 194 943 11 80 96 = 236070597 := by decide +kernel
private theorem b_11_6 : block 541 437 194 943 11 96 112 = 225204712 := by decide +kernel
private theorem b_11_7 : block 541 437 194 943 11 112 128 = 211884719 := by decide +kernel
private theorem b_11_8 : block 541 437 194 943 11 128 144 = 193463841 := by decide +kernel
private theorem b_11_9 : block 541 437 194 943 11 144 160 = 167494360 := by decide +kernel
private theorem b_11_10 : block 541 437 194 943 11 160 176 = 131511384 := by decide +kernel
private theorem b_11_11 : block 541 437 194 943 11 176 184 = 48452796 := by decide +kernel
private theorem row_11 : row 541 437 194 943 11 = 2604398256 := by
  rw [row_eq_block 541 437 194 943 11]
  have h0 : block 541 437 194 943 11 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 11 0 16 = 310330004 := advance (by decide) h0 b_11_0
  have h2 : block 541 437 194 943 11 0 32 = 603297421 := advance (by decide) h1 b_11_1
  have h3 : block 541 437 194 943 11 0 48 = 880186760 := advance (by decide) h2 b_11_2
  have h4 : block 541 437 194 943 11 0 64 = 1142166892 := advance (by decide) h3 b_11_3
  have h5 : block 541 437 194 943 11 0 80 = 1390315847 := advance (by decide) h4 b_11_4
  have h6 : block 541 437 194 943 11 0 96 = 1626386444 := advance (by decide) h5 b_11_5
  have h7 : block 541 437 194 943 11 0 112 = 1851591156 := advance (by decide) h6 b_11_6
  have h8 : block 541 437 194 943 11 0 128 = 2063475875 := advance (by decide) h7 b_11_7
  have h9 : block 541 437 194 943 11 0 144 = 2256939716 := advance (by decide) h8 b_11_8
  have h10 : block 541 437 194 943 11 0 160 = 2424434076 := advance (by decide) h9 b_11_9
  have h11 : block 541 437 194 943 11 0 176 = 2555945460 := advance (by decide) h10 b_11_10
  have h12 : block 541 437 194 943 11 0 184 = 2604398256 := advance (by decide) h11 b_11_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (10 + r)) 2 = 5236653300 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (10 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (10 + r)) 1 = 2632255044 := advanceRow h0 row_10
  have h2 : sumTo (fun r => row 541 437 194 943 (10 + r)) 2 = 5236653300 := advanceRow h1 row_11
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank7
