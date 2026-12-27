/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 42..44 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank21
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_42_0 : block 541 437 194 943 42 0 16 = 275764978 := by decide +kernel
private theorem b_42_1 : block 541 437 194 943 42 16 32 = 260274631 := by decide +kernel
private theorem b_42_2 : block 541 437 194 943 42 32 48 = 244376415 := by decide +kernel
private theorem b_42_3 : block 541 437 194 943 42 48 64 = 227954098 := by decide +kernel
private theorem b_42_4 : block 541 437 194 943 42 64 80 = 210913393 := by decide +kernel
private theorem b_42_5 : block 541 437 194 943 42 80 96 = 191890177 := by decide +kernel
private theorem b_42_6 : block 541 437 194 943 42 96 112 = 166019016 := by decide +kernel
private theorem b_42_7 : block 541 437 194 943 42 112 128 = 130382991 := by decide +kernel
private theorem b_42_8 : block 541 437 194 943 42 128 144 = 82535425 := by decide +kernel
private theorem b_42_9 : block 541 437 194 943 42 144 153 = 19997604 := by decide +kernel
private theorem row_42 : row 541 437 194 943 42 = 1810108728 := by
  rw [row_eq_block 541 437 194 943 42]
  have h0 : block 541 437 194 943 42 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 42 0 16 = 275764978 := advance (by decide) h0 b_42_0
  have h2 : block 541 437 194 943 42 0 32 = 536039609 := advance (by decide) h1 b_42_1
  have h3 : block 541 437 194 943 42 0 48 = 780416024 := advance (by decide) h2 b_42_2
  have h4 : block 541 437 194 943 42 0 64 = 1008370122 := advance (by decide) h3 b_42_3
  have h5 : block 541 437 194 943 42 0 80 = 1219283515 := advance (by decide) h4 b_42_4
  have h6 : block 541 437 194 943 42 0 96 = 1411173692 := advance (by decide) h5 b_42_5
  have h7 : block 541 437 194 943 42 0 112 = 1577192708 := advance (by decide) h6 b_42_6
  have h8 : block 541 437 194 943 42 0 128 = 1707575699 := advance (by decide) h7 b_42_7
  have h9 : block 541 437 194 943 42 0 144 = 1790111124 := advance (by decide) h8 b_42_8
  have h10 : block 541 437 194 943 42 0 153 = 1810108728 := advance (by decide) h9 b_42_9
  exact h10
private theorem b_43_0 : block 541 437 194 943 43 0 16 = 274941540 := by decide +kernel
private theorem b_43_1 : block 541 437 194 943 43 16 32 = 259347769 := by decide +kernel
private theorem b_43_2 : block 541 437 194 943 43 32 48 = 243291515 := by decide +kernel
private theorem b_43_3 : block 541 437 194 943 43 48 64 = 226656548 := by decide +kernel
private theorem b_43_4 : block 541 437 194 943 43 64 80 = 209342159 := by decide +kernel
private theorem b_43_5 : block 541 437 194 943 43 80 96 = 189783585 := by decide +kernel
private theorem b_43_6 : block 541 437 194 943 43 96 112 = 163094248 := by decide +kernel
private theorem b_43_7 : block 541 437 194 943 43 112 128 = 126410671 := by decide +kernel
private theorem b_43_8 : block 541 437 194 943 43 128 144 = 77286177 := by decide +kernel
private theorem b_43_9 : block 541 437 194 943 43 144 152 = 15664572 := by decide +kernel
private theorem row_43 : row 541 437 194 943 43 = 1785818784 := by
  rw [row_eq_block 541 437 194 943 43]
  have h0 : block 541 437 194 943 43 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 43 0 16 = 274941540 := advance (by decide) h0 b_43_0
  have h2 : block 541 437 194 943 43 0 32 = 534289309 := advance (by decide) h1 b_43_1
  have h3 : block 541 437 194 943 43 0 48 = 777580824 := advance (by decide) h2 b_43_2
  have h4 : block 541 437 194 943 43 0 64 = 1004237372 := advance (by decide) h3 b_43_3
  have h5 : block 541 437 194 943 43 0 80 = 1213579531 := advance (by decide) h4 b_43_4
  have h6 : block 541 437 194 943 43 0 96 = 1403363116 := advance (by decide) h5 b_43_5
  have h7 : block 541 437 194 943 43 0 112 = 1566457364 := advance (by decide) h6 b_43_6
  have h8 : block 541 437 194 943 43 0 128 = 1692868035 := advance (by decide) h7 b_43_7
  have h9 : block 541 437 194 943 43 0 144 = 1770154212 := advance (by decide) h8 b_43_8
  have h10 : block 541 437 194 943 43 0 152 = 1785818784 := advance (by decide) h9 b_43_9
  exact h10
private theorem b_44_0 : block 541 437 194 943 44 0 16 = 274121542 := by decide +kernel
private theorem b_44_1 : block 541 437 194 943 44 16 32 = 258414107 := by decide +kernel
private theorem b_44_2 : block 541 437 194 943 44 32 48 = 242189575 := by decide +kernel
private theorem b_44_3 : block 541 437 194 943 44 48 64 = 225331718 := by decide +kernel
private theorem b_44_4 : block 541 437 194 943 44 64 80 = 207731269 := by decide +kernel
private theorem b_44_5 : block 541 437 194 943 44 80 96 = 187614289 := by decide +kernel
private theorem b_44_6 : block 541 437 194 943 44 96 112 = 160086296 := by decide +kernel
private theorem b_44_7 : block 541 437 194 943 44 112 128 = 122334687 := by decide +kernel
private theorem b_44_8 : block 541 437 194 943 44 128 144 = 71912785 := by decide +kernel
private theorem b_44_9 : block 541 437 194 943 44 144 151 = 11832128 := by decide +kernel
private theorem row_44 : row 541 437 194 943 44 = 1761568396 := by
  rw [row_eq_block 541 437 194 943 44]
  have h0 : block 541 437 194 943 44 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 44 0 16 = 274121542 := advance (by decide) h0 b_44_0
  have h2 : block 541 437 194 943 44 0 32 = 532535649 := advance (by decide) h1 b_44_1
  have h3 : block 541 437 194 943 44 0 48 = 774725224 := advance (by decide) h2 b_44_2
  have h4 : block 541 437 194 943 44 0 64 = 1000056942 := advance (by decide) h3 b_44_3
  have h5 : block 541 437 194 943 44 0 80 = 1207788211 := advance (by decide) h4 b_44_4
  have h6 : block 541 437 194 943 44 0 96 = 1395402500 := advance (by decide) h5 b_44_5
  have h7 : block 541 437 194 943 44 0 112 = 1555488796 := advance (by decide) h6 b_44_6
  have h8 : block 541 437 194 943 44 0 128 = 1677823483 := advance (by decide) h7 b_44_7
  have h9 : block 541 437 194 943 44 0 144 = 1749736268 := advance (by decide) h8 b_44_8
  have h10 : block 541 437 194 943 44 0 151 = 1761568396 := advance (by decide) h9 b_44_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (42 + r)) 3 = 5357495908 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (42 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (42 + r)) 1 = 1810108728 := advanceRow h0 row_42
  have h2 : sumTo (fun r => row 541 437 194 943 (42 + r)) 2 = 3595927512 := advanceRow h1 row_43
  have h3 : sumTo (fun r => row 541 437 194 943 (42 + r)) 3 = 5357495908 := advanceRow h2 row_44
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank21
