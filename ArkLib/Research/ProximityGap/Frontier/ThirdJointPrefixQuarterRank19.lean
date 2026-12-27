/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 36..38 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank19
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_36_0 : block 541 437 194 943 36 0 16 = 280853110 := by decide +kernel
private theorem b_36_1 : block 541 437 194 943 36 16 32 = 265768267 := by decide +kernel
private theorem b_36_2 : block 541 437 194 943 36 32 48 = 250603239 := by decide +kernel
private theorem b_36_3 : block 541 437 194 943 36 48 64 = 235241782 := by decide +kernel
private theorem b_36_4 : block 541 437 194 943 36 64 80 = 219600505 := by decide +kernel
private theorem b_36_5 : block 541 437 194 943 36 80 96 = 203313297 := by decide +kernel
private theorem b_36_6 : block 541 437 194 943 36 96 112 = 181921112 := by decide +kernel
private theorem b_36_7 : block 541 437 194 943 36 112 128 = 152140319 := by decide +kernel
private theorem b_36_8 : block 541 437 194 943 36 128 144 = 111524241 := by decide +kernel
private theorem b_36_9 : block 541 437 194 943 36 144 159 = 55888140 := by decide +kernel
private theorem row_36 : row 541 437 194 943 36 = 1956854012 := by
  rw [row_eq_block 541 437 194 943 36]
  have h0 : block 541 437 194 943 36 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 36 0 16 = 280853110 := advance (by decide) h0 b_36_0
  have h2 : block 541 437 194 943 36 0 32 = 546621377 := advance (by decide) h1 b_36_1
  have h3 : block 541 437 194 943 36 0 48 = 797224616 := advance (by decide) h2 b_36_2
  have h4 : block 541 437 194 943 36 0 64 = 1032466398 := advance (by decide) h3 b_36_3
  have h5 : block 541 437 194 943 36 0 80 = 1252066903 := advance (by decide) h4 b_36_4
  have h6 : block 541 437 194 943 36 0 96 = 1455380200 := advance (by decide) h5 b_36_5
  have h7 : block 541 437 194 943 36 0 112 = 1637301312 := advance (by decide) h6 b_36_6
  have h8 : block 541 437 194 943 36 0 128 = 1789441631 := advance (by decide) h7 b_36_7
  have h9 : block 541 437 194 943 36 0 144 = 1900965872 := advance (by decide) h8 b_36_8
  have h10 : block 541 437 194 943 36 0 159 = 1956854012 := advance (by decide) h9 b_36_9
  exact h10
private theorem b_37_0 : block 541 437 194 943 37 0 16 = 279980808 := by decide +kernel
private theorem b_37_1 : block 541 437 194 943 37 16 32 = 264853981 := by decide +kernel
private theorem b_37_2 : block 541 437 194 943 37 32 48 = 249592355 := by decide +kernel
private theorem b_37_3 : block 541 437 194 943 37 48 64 = 234079688 := by decide +kernel
private theorem b_37_4 : block 541 437 194 943 37 64 80 = 218232683 := by decide +kernel
private theorem b_37_5 : block 541 437 194 943 37 80 96 = 201545297 := by decide +kernel
private theorem b_37_6 : block 541 437 194 943 37 96 112 = 179457816 := by decide +kernel
private theorem b_37_7 : block 541 437 194 943 37 112 128 = 148752351 := by decide +kernel
private theorem b_37_8 : block 541 437 194 943 37 128 144 = 106982225 := by decide +kernel
private theorem b_37_9 : block 541 437 194 943 37 144 158 = 48782734 := by decide +kernel
private theorem row_37 : row 541 437 194 943 37 = 1932259938 := by
  rw [row_eq_block 541 437 194 943 37]
  have h0 : block 541 437 194 943 37 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 37 0 16 = 279980808 := advance (by decide) h0 b_37_0
  have h2 : block 541 437 194 943 37 0 32 = 544834789 := advance (by decide) h1 b_37_1
  have h3 : block 541 437 194 943 37 0 48 = 794427144 := advance (by decide) h2 b_37_2
  have h4 : block 541 437 194 943 37 0 64 = 1028506832 := advance (by decide) h3 b_37_3
  have h5 : block 541 437 194 943 37 0 80 = 1246739515 := advance (by decide) h4 b_37_4
  have h6 : block 541 437 194 943 37 0 96 = 1448284812 := advance (by decide) h5 b_37_5
  have h7 : block 541 437 194 943 37 0 112 = 1627742628 := advance (by decide) h6 b_37_6
  have h8 : block 541 437 194 943 37 0 128 = 1776494979 := advance (by decide) h7 b_37_7
  have h9 : block 541 437 194 943 37 0 144 = 1883477204 := advance (by decide) h8 b_37_8
  have h10 : block 541 437 194 943 37 0 158 = 1932259938 := advance (by decide) h9 b_37_9
  exact h10
private theorem b_38_0 : block 541 437 194 943 38 0 16 = 279120010 := by decide +kernel
private theorem b_38_1 : block 541 437 194 943 38 16 32 = 263940959 := by decide +kernel
private theorem b_38_2 : block 541 437 194 943 38 32 48 = 248572495 := by decide +kernel
private theorem b_38_3 : block 541 437 194 943 38 48 64 = 232898378 := by decide +kernel
private theorem b_38_4 : block 541 437 194 943 38 64 80 = 216834979 := by decide +kernel
private theorem b_38_5 : block 541 437 194 943 38 80 96 = 199725345 := by decide +kernel
private theorem b_38_6 : block 541 437 194 943 38 96 112 = 176922088 := by decide +kernel
private theorem b_38_7 : block 541 437 194 943 38 112 128 = 145271471 := by decide +kernel
private theorem b_38_8 : block 541 437 194 943 38 128 144 = 102326817 := by decide +kernel
private theorem b_38_9 : block 541 437 194 943 38 144 157 = 42112642 := by decide +kernel
private theorem row_38 : row 541 437 194 943 38 = 1907725184 := by
  rw [row_eq_block 541 437 194 943 38]
  have h0 : block 541 437 194 943 38 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 38 0 16 = 279120010 := advance (by decide) h0 b_38_0
  have h2 : block 541 437 194 943 38 0 32 = 543060969 := advance (by decide) h1 b_38_1
  have h3 : block 541 437 194 943 38 0 48 = 791633464 := advance (by decide) h2 b_38_2
  have h4 : block 541 437 194 943 38 0 64 = 1024531842 := advance (by decide) h3 b_38_3
  have h5 : block 541 437 194 943 38 0 80 = 1241366821 := advance (by decide) h4 b_38_4
  have h6 : block 541 437 194 943 38 0 96 = 1441092166 := advance (by decide) h5 b_38_5
  have h7 : block 541 437 194 943 38 0 112 = 1618014254 := advance (by decide) h6 b_38_6
  have h8 : block 541 437 194 943 38 0 128 = 1763285725 := advance (by decide) h7 b_38_7
  have h9 : block 541 437 194 943 38 0 144 = 1865612542 := advance (by decide) h8 b_38_8
  have h10 : block 541 437 194 943 38 0 157 = 1907725184 := advance (by decide) h9 b_38_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (36 + r)) 3 = 5796839134 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (36 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (36 + r)) 1 = 1956854012 := advanceRow h0 row_36
  have h2 : sumTo (fun r => row 541 437 194 943 (36 + r)) 2 = 3889113950 := advanceRow h1 row_37
  have h3 : sumTo (fun r => row 541 437 194 943 (36 + r)) 3 = 5796839134 := advanceRow h2 row_38
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank19
