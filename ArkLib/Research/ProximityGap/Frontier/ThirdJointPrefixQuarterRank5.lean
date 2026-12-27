/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 6..7 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank5
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_6_0 : block 541 437 194 943 6 0 16 = 318875407 := by decide +kernel
private theorem b_6_1 : block 541 437 194 943 6 16 32 = 300450753 := by decide +kernel
private theorem b_6_2 : block 541 437 194 943 6 32 48 = 283422159 := by decide +kernel
private theorem b_6_3 : block 541 437 194 943 6 48 64 = 267835402 := by decide +kernel
private theorem b_6_4 : block 541 437 194 943 6 64 80 = 253598245 := by decide +kernel
private theorem b_6_5 : block 541 437 194 943 6 80 96 = 241345807 := by decide +kernel
private theorem b_6_6 : block 541 437 194 943 6 96 112 = 231027432 := by decide +kernel
private theorem b_6_7 : block 541 437 194 943 6 112 128 = 219463599 := by decide +kernel
private theorem b_6_8 : block 541 437 194 943 6 128 144 = 203945761 := by decide +kernel
private theorem b_6_9 : block 541 437 194 943 6 144 160 = 182026200 := by decide +kernel
private theorem b_6_10 : block 541 437 194 943 6 160 176 = 151240024 := by decide +kernel
private theorem b_6_11 : block 541 437 194 943 6 176 189 = 92456546 := by decide +kernel
private theorem row_6 : row 541 437 194 943 6 = 2745687335 := by
  rw [row_eq_block 541 437 194 943 6]
  have h0 : block 541 437 194 943 6 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 6 0 16 = 318875407 := advance (by decide) h0 b_6_0
  have h2 : block 541 437 194 943 6 0 32 = 619326160 := advance (by decide) h1 b_6_1
  have h3 : block 541 437 194 943 6 0 48 = 902748319 := advance (by decide) h2 b_6_2
  have h4 : block 541 437 194 943 6 0 64 = 1170583721 := advance (by decide) h3 b_6_3
  have h5 : block 541 437 194 943 6 0 80 = 1424181966 := advance (by decide) h4 b_6_4
  have h6 : block 541 437 194 943 6 0 96 = 1665527773 := advance (by decide) h5 b_6_5
  have h7 : block 541 437 194 943 6 0 112 = 1896555205 := advance (by decide) h6 b_6_6
  have h8 : block 541 437 194 943 6 0 128 = 2116018804 := advance (by decide) h7 b_6_7
  have h9 : block 541 437 194 943 6 0 144 = 2319964565 := advance (by decide) h8 b_6_8
  have h10 : block 541 437 194 943 6 0 160 = 2501990765 := advance (by decide) h9 b_6_9
  have h11 : block 541 437 194 943 6 0 176 = 2653230789 := advance (by decide) h10 b_6_10
  have h12 : block 541 437 194 943 6 0 189 = 2745687335 := advance (by decide) h11 b_6_11
  exact h12
private theorem b_7_0 : block 541 437 194 943 7 0 16 = 317117019 := by decide +kernel
private theorem b_7_1 : block 541 437 194 943 7 16 32 = 298873645 := by decide +kernel
private theorem b_7_2 : block 541 437 194 943 7 32 48 = 282055595 := by decide +kernel
private theorem b_7_3 : block 541 437 194 943 7 48 64 = 266624828 := by decide +kernel
private theorem b_7_4 : block 541 437 194 943 7 64 80 = 252489347 := by decide +kernel
private theorem b_7_5 : block 541 437 194 943 7 80 96 = 240293343 := by decide +kernel
private theorem b_7_6 : block 541 437 194 943 7 96 112 = 229903816 := by decide +kernel
private theorem b_7_7 : block 541 437 194 943 7 112 128 = 218029711 := by decide +kernel
private theorem b_7_8 : block 541 437 194 943 7 128 144 = 201972225 := by decide +kernel
private theorem b_7_9 : block 541 437 194 943 7 144 160 = 179283640 := by decide +kernel
private theorem b_7_10 : block 541 437 194 943 7 160 176 = 147499064 := by decide +kernel
private theorem b_7_11 : block 541 437 194 943 7 176 188 = 82891110 := by decide +kernel
private theorem row_7 : row 541 437 194 943 7 = 2717033343 := by
  rw [row_eq_block 541 437 194 943 7]
  have h0 : block 541 437 194 943 7 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 7 0 16 = 317117019 := advance (by decide) h0 b_7_0
  have h2 : block 541 437 194 943 7 0 32 = 615990664 := advance (by decide) h1 b_7_1
  have h3 : block 541 437 194 943 7 0 48 = 898046259 := advance (by decide) h2 b_7_2
  have h4 : block 541 437 194 943 7 0 64 = 1164671087 := advance (by decide) h3 b_7_3
  have h5 : block 541 437 194 943 7 0 80 = 1417160434 := advance (by decide) h4 b_7_4
  have h6 : block 541 437 194 943 7 0 96 = 1657453777 := advance (by decide) h5 b_7_5
  have h7 : block 541 437 194 943 7 0 112 = 1887357593 := advance (by decide) h6 b_7_6
  have h8 : block 541 437 194 943 7 0 128 = 2105387304 := advance (by decide) h7 b_7_7
  have h9 : block 541 437 194 943 7 0 144 = 2307359529 := advance (by decide) h8 b_7_8
  have h10 : block 541 437 194 943 7 0 160 = 2486643169 := advance (by decide) h9 b_7_9
  have h11 : block 541 437 194 943 7 0 176 = 2634142233 := advance (by decide) h10 b_7_10
  have h12 : block 541 437 194 943 7 0 188 = 2717033343 := advance (by decide) h11 b_7_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (6 + r)) 2 = 5462720678 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (6 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (6 + r)) 1 = 2745687335 := advanceRow h0 row_6
  have h2 : sumTo (fun r => row 541 437 194 943 (6 + r)) 2 = 5462720678 := advanceRow h1 row_7
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank5
