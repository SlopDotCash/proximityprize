/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 36..37 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank31
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_36_0 : block 530 525 231 1220 36 0 16 = 303400156 := by decide +kernel
private theorem b_36_1 : block 530 525 231 1220 36 16 32 = 285464593 := by decide +kernel
private theorem b_36_2 : block 530 525 231 1220 36 32 48 = 268701657 := by decide +kernel
private theorem b_36_3 : block 530 525 231 1220 36 48 64 = 253461139 := by decide +kernel
private theorem b_36_4 : block 530 525 231 1220 36 64 80 = 239629764 := by decide +kernel
private theorem b_36_5 : block 530 525 231 1220 36 80 96 = 227182317 := by decide +kernel
private theorem b_36_6 : block 530 525 231 1220 36 96 112 = 216478959 := by decide +kernel
private theorem b_36_7 : block 530 525 231 1220 36 112 128 = 204996121 := by decide +kernel
private theorem b_36_8 : block 530 525 231 1220 36 128 144 = 189767648 := by decide +kernel
private theorem b_36_9 : block 530 525 231 1220 36 144 160 = 168346023 := by decide +kernel
private theorem b_36_10 : block 530 525 231 1220 36 160 176 = 138284509 := by decide +kernel
private theorem b_36_11 : block 530 525 231 1220 36 176 192 = 97128968 := by decide +kernel
private theorem b_36_12 : block 530 525 231 1220 36 192 196 = 16315662 := by decide +kernel
private theorem row_36 : row 530 525 231 1220 36 = 2609157516 := by
  rw [row_eq_block 530 525 231 1220 36]
  have h0 : block 530 525 231 1220 36 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 36 0 16 = 303400156 := advance (by decide) h0 b_36_0
  have h2 : block 530 525 231 1220 36 0 32 = 588864749 := advance (by decide) h1 b_36_1
  have h3 : block 530 525 231 1220 36 0 48 = 857566406 := advance (by decide) h2 b_36_2
  have h4 : block 530 525 231 1220 36 0 64 = 1111027545 := advance (by decide) h3 b_36_3
  have h5 : block 530 525 231 1220 36 0 80 = 1350657309 := advance (by decide) h4 b_36_4
  have h6 : block 530 525 231 1220 36 0 96 = 1577839626 := advance (by decide) h5 b_36_5
  have h7 : block 530 525 231 1220 36 0 112 = 1794318585 := advance (by decide) h6 b_36_6
  have h8 : block 530 525 231 1220 36 0 128 = 1999314706 := advance (by decide) h7 b_36_7
  have h9 : block 530 525 231 1220 36 0 144 = 2189082354 := advance (by decide) h8 b_36_8
  have h10 : block 530 525 231 1220 36 0 160 = 2357428377 := advance (by decide) h9 b_36_9
  have h11 : block 530 525 231 1220 36 0 176 = 2495712886 := advance (by decide) h10 b_36_10
  have h12 : block 530 525 231 1220 36 0 192 = 2592841854 := advance (by decide) h11 b_36_11
  have h13 : block 530 525 231 1220 36 0 196 = 2609157516 := advance (by decide) h12 b_36_12
  exact h13
private theorem b_37_0 : block 530 525 231 1220 37 0 16 = 301702831 := by decide +kernel
private theorem b_37_1 : block 530 525 231 1220 37 16 32 = 283868550 := by decide +kernel
private theorem b_37_2 : block 530 525 231 1220 37 32 48 = 267328859 := by decide +kernel
private theorem b_37_3 : block 530 525 231 1220 37 48 64 = 252260031 := by decide +kernel
private theorem b_37_4 : block 530 525 231 1220 37 64 80 = 238545734 := by decide +kernel
private theorem b_37_5 : block 530 525 231 1220 37 80 96 = 226162095 := by decide +kernel
private theorem b_37_6 : block 530 525 231 1220 37 96 112 = 215423497 := by decide +kernel
private theorem b_37_7 : block 530 525 231 1220 37 112 128 = 203666713 := by decide +kernel
private theorem b_37_8 : block 530 525 231 1220 37 128 144 = 187934432 := by decide +kernel
private theorem b_37_9 : block 530 525 231 1220 37 144 160 = 165779623 := by decide +kernel
private theorem b_37_10 : block 530 525 231 1220 37 160 176 = 134755549 := by decide +kernel
private theorem b_37_11 : block 530 525 231 1220 37 176 192 = 92408072 := by decide +kernel
private theorem b_37_12 : block 530 525 231 1220 37 192 195 = 11532568 := by decide +kernel
private theorem row_37 : row 530 525 231 1220 37 = 2581368554 := by
  rw [row_eq_block 530 525 231 1220 37]
  have h0 : block 530 525 231 1220 37 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 37 0 16 = 301702831 := advance (by decide) h0 b_37_0
  have h2 : block 530 525 231 1220 37 0 32 = 585571381 := advance (by decide) h1 b_37_1
  have h3 : block 530 525 231 1220 37 0 48 = 852900240 := advance (by decide) h2 b_37_2
  have h4 : block 530 525 231 1220 37 0 64 = 1105160271 := advance (by decide) h3 b_37_3
  have h5 : block 530 525 231 1220 37 0 80 = 1343706005 := advance (by decide) h4 b_37_4
  have h6 : block 530 525 231 1220 37 0 96 = 1569868100 := advance (by decide) h5 b_37_5
  have h7 : block 530 525 231 1220 37 0 112 = 1785291597 := advance (by decide) h6 b_37_6
  have h8 : block 530 525 231 1220 37 0 128 = 1988958310 := advance (by decide) h7 b_37_7
  have h9 : block 530 525 231 1220 37 0 144 = 2176892742 := advance (by decide) h8 b_37_8
  have h10 : block 530 525 231 1220 37 0 160 = 2342672365 := advance (by decide) h9 b_37_9
  have h11 : block 530 525 231 1220 37 0 176 = 2477427914 := advance (by decide) h10 b_37_10
  have h12 : block 530 525 231 1220 37 0 192 = 2569835986 := advance (by decide) h11 b_37_11
  have h13 : block 530 525 231 1220 37 0 195 = 2581368554 := advance (by decide) h12 b_37_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (36 + r)) 2 = 5190526070 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (36 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (36 + r)) 1 = 2609157516 := advanceRow h0 row_36
  have h2 : sumTo (fun r => row 530 525 231 1220 (36 + r)) 2 = 5190526070 := advanceRow h1 row_37
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank31
