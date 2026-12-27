/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 20..21 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank12
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_20_0 : block 541 437 194 943 20 0 16 = 297471190 := by decide +kernel
private theorem b_20_1 : block 541 437 194 943 20 16 32 = 281665451 := by decide +kernel
private theorem b_20_2 : block 541 437 194 943 20 32 48 = 266653351 := by decide +kernel
private theorem b_20_3 : block 541 437 194 943 20 48 64 = 252318614 := by decide +kernel
private theorem b_20_4 : block 541 437 194 943 20 64 80 = 238573081 := by decide +kernel
private theorem b_20_5 : block 541 437 194 943 20 80 96 = 226069497 := by decide +kernel
private theorem b_20_6 : block 541 437 194 943 20 96 112 = 212945368 := by decide +kernel
private theorem b_20_7 : block 541 437 194 943 20 112 128 = 195174047 := by decide +kernel
private theorem b_20_8 : block 541 437 194 943 20 128 144 = 170237457 := by decide +kernel
private theorem b_20_9 : block 541 437 194 943 20 144 160 = 135687880 := by decide +kernel
private theorem b_20_10 : block 541 437 194 943 20 160 175 = 85123260 := by decide +kernel
private theorem row_20 : row 541 437 194 943 20 = 2361919196 := by
  rw [row_eq_block 541 437 194 943 20]
  have h0 : block 541 437 194 943 20 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 20 0 16 = 297471190 := advance (by decide) h0 b_20_0
  have h2 : block 541 437 194 943 20 0 32 = 579136641 := advance (by decide) h1 b_20_1
  have h3 : block 541 437 194 943 20 0 48 = 845789992 := advance (by decide) h2 b_20_2
  have h4 : block 541 437 194 943 20 0 64 = 1098108606 := advance (by decide) h3 b_20_3
  have h5 : block 541 437 194 943 20 0 80 = 1336681687 := advance (by decide) h4 b_20_4
  have h6 : block 541 437 194 943 20 0 96 = 1562751184 := advance (by decide) h5 b_20_5
  have h7 : block 541 437 194 943 20 0 112 = 1775696552 := advance (by decide) h6 b_20_6
  have h8 : block 541 437 194 943 20 0 128 = 1970870599 := advance (by decide) h7 b_20_7
  have h9 : block 541 437 194 943 20 0 144 = 2141108056 := advance (by decide) h8 b_20_8
  have h10 : block 541 437 194 943 20 0 160 = 2276795936 := advance (by decide) h9 b_20_9
  have h11 : block 541 437 194 943 20 0 175 = 2361919196 := advance (by decide) h10 b_20_10
  exact h11
private theorem b_21_0 : block 541 437 194 943 21 0 16 = 296232040 := by decide +kernel
private theorem b_21_1 : block 541 437 194 943 21 16 32 = 280548157 := by decide +kernel
private theorem b_21_2 : block 541 437 194 943 21 32 48 = 265603299 := by decide +kernel
private theorem b_21_3 : block 541 437 194 943 21 48 64 = 251281192 := by decide +kernel
private theorem b_21_4 : block 541 437 194 943 21 64 80 = 237493975 := by decide +kernel
private theorem b_21_5 : block 541 437 194 943 21 80 96 = 224877677 := by decide +kernel
private theorem b_21_6 : block 541 437 194 943 21 96 112 = 211397272 := by decide +kernel
private theorem b_21_7 : block 541 437 194 943 21 112 128 = 193028959 := by decide +kernel
private theorem b_21_8 : block 541 437 194 943 21 128 144 = 167266001 := by decide +kernel
private theorem b_21_9 : block 541 437 194 943 21 144 160 = 131660680 := by decide +kernel
private theorem b_21_10 : block 541 437 194 943 21 160 174 = 76381550 := by decide +kernel
private theorem row_21 : row 541 437 194 943 21 = 2335770802 := by
  rw [row_eq_block 541 437 194 943 21]
  have h0 : block 541 437 194 943 21 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 21 0 16 = 296232040 := advance (by decide) h0 b_21_0
  have h2 : block 541 437 194 943 21 0 32 = 576780197 := advance (by decide) h1 b_21_1
  have h3 : block 541 437 194 943 21 0 48 = 842383496 := advance (by decide) h2 b_21_2
  have h4 : block 541 437 194 943 21 0 64 = 1093664688 := advance (by decide) h3 b_21_3
  have h5 : block 541 437 194 943 21 0 80 = 1331158663 := advance (by decide) h4 b_21_4
  have h6 : block 541 437 194 943 21 0 96 = 1556036340 := advance (by decide) h5 b_21_5
  have h7 : block 541 437 194 943 21 0 112 = 1767433612 := advance (by decide) h6 b_21_6
  have h8 : block 541 437 194 943 21 0 128 = 1960462571 := advance (by decide) h7 b_21_7
  have h9 : block 541 437 194 943 21 0 144 = 2127728572 := advance (by decide) h8 b_21_8
  have h10 : block 541 437 194 943 21 0 160 = 2259389252 := advance (by decide) h9 b_21_9
  have h11 : block 541 437 194 943 21 0 174 = 2335770802 := advance (by decide) h10 b_21_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (20 + r)) 2 = 4697689998 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (20 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (20 + r)) 1 = 2361919196 := advanceRow h0 row_20
  have h2 : sumTo (fun r => row 541 437 194 943 (20 + r)) 2 = 4697689998 := advanceRow h1 row_21
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank12
