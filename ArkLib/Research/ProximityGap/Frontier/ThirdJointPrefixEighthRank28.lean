/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 30..31 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank28
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_30_0 : block 530 525 231 1220 30 0 16 = 313588464 := by decide +kernel
private theorem b_30_1 : block 530 525 231 1220 30 16 32 = 295487528 := by decide +kernel
private theorem b_30_2 : block 530 525 231 1220 30 32 48 = 277699173 := by decide +kernel
private theorem b_30_3 : block 530 525 231 1220 30 48 64 = 261222859 := by decide +kernel
private theorem b_30_4 : block 530 525 231 1220 30 64 80 = 246473976 := by decide +kernel
private theorem b_30_5 : block 530 525 231 1220 30 80 96 = 233428641 := by decide +kernel
private theorem b_30_6 : block 530 525 231 1220 30 96 112 = 222604580 := by decide +kernel
private theorem b_30_7 : block 530 525 231 1220 30 112 128 = 212329689 := by decide +kernel
private theorem b_30_8 : block 530 525 231 1220 30 128 144 = 199693984 := by decide +kernel
private theorem b_30_9 : block 530 525 231 1220 30 144 160 = 182241383 := by decide +kernel
private theorem b_30_10 : block 530 525 231 1220 30 160 176 = 157525149 := by decide +kernel
private theorem b_30_11 : block 530 525 231 1220 30 176 192 = 123091144 := by decide +kernel
private theorem b_30_12 : block 530 525 231 1220 30 192 202 = 54129640 := by decide +kernel
private theorem row_30 : row 530 525 231 1220 30 = 2779516210 := by
  rw [row_eq_block 530 525 231 1220 30]
  have h0 : block 530 525 231 1220 30 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 30 0 16 = 313588464 := advance (by decide) h0 b_30_0
  have h2 : block 530 525 231 1220 30 0 32 = 609075992 := advance (by decide) h1 b_30_1
  have h3 : block 530 525 231 1220 30 0 48 = 886775165 := advance (by decide) h2 b_30_2
  have h4 : block 530 525 231 1220 30 0 64 = 1147998024 := advance (by decide) h3 b_30_3
  have h5 : block 530 525 231 1220 30 0 80 = 1394472000 := advance (by decide) h4 b_30_4
  have h6 : block 530 525 231 1220 30 0 96 = 1627900641 := advance (by decide) h5 b_30_5
  have h7 : block 530 525 231 1220 30 0 112 = 1850505221 := advance (by decide) h6 b_30_6
  have h8 : block 530 525 231 1220 30 0 128 = 2062834910 := advance (by decide) h7 b_30_7
  have h9 : block 530 525 231 1220 30 0 144 = 2262528894 := advance (by decide) h8 b_30_8
  have h10 : block 530 525 231 1220 30 0 160 = 2444770277 := advance (by decide) h9 b_30_9
  have h11 : block 530 525 231 1220 30 0 176 = 2602295426 := advance (by decide) h10 b_30_10
  have h12 : block 530 525 231 1220 30 0 192 = 2725386570 := advance (by decide) h11 b_30_11
  have h13 : block 530 525 231 1220 30 0 202 = 2779516210 := advance (by decide) h12 b_30_12
  exact h13
private theorem b_31_0 : block 530 525 231 1220 31 0 16 = 311890320 := by decide +kernel
private theorem b_31_1 : block 530 525 231 1220 31 16 32 = 293796314 := by decide +kernel
private theorem b_31_2 : block 530 525 231 1220 31 32 48 = 276107992 := by decide +kernel
private theorem b_31_3 : block 530 525 231 1220 31 48 64 = 259856439 := by decide +kernel
private theorem b_31_4 : block 530 525 231 1220 31 64 80 = 245286074 := by decide +kernel
private theorem b_31_5 : block 530 525 231 1220 31 80 96 = 232365987 := by decide +kernel
private theorem b_31_6 : block 530 525 231 1220 31 96 112 = 221599419 := by decide +kernel
private theorem b_31_7 : block 530 525 231 1220 31 112 128 = 211175001 := by decide +kernel
private theorem b_31_8 : block 530 525 231 1220 31 128 144 = 198158368 := by decide +kernel
private theorem b_31_9 : block 530 525 231 1220 31 144 160 = 180095463 := by decide +kernel
private theorem b_31_10 : block 530 525 231 1220 31 160 176 = 154539549 := by decide +kernel
private theorem b_31_11 : block 530 525 231 1220 31 176 192 = 119036488 := by decide +kernel
private theorem b_31_12 : block 530 525 231 1220 31 192 201 = 46793487 := by decide +kernel
private theorem row_31 : row 530 525 231 1220 31 = 2750700901 := by
  rw [row_eq_block 530 525 231 1220 31]
  have h0 : block 530 525 231 1220 31 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 31 0 16 = 311890320 := advance (by decide) h0 b_31_0
  have h2 : block 530 525 231 1220 31 0 32 = 605686634 := advance (by decide) h1 b_31_1
  have h3 : block 530 525 231 1220 31 0 48 = 881794626 := advance (by decide) h2 b_31_2
  have h4 : block 530 525 231 1220 31 0 64 = 1141651065 := advance (by decide) h3 b_31_3
  have h5 : block 530 525 231 1220 31 0 80 = 1386937139 := advance (by decide) h4 b_31_4
  have h6 : block 530 525 231 1220 31 0 96 = 1619303126 := advance (by decide) h5 b_31_5
  have h7 : block 530 525 231 1220 31 0 112 = 1840902545 := advance (by decide) h6 b_31_6
  have h8 : block 530 525 231 1220 31 0 128 = 2052077546 := advance (by decide) h7 b_31_7
  have h9 : block 530 525 231 1220 31 0 144 = 2250235914 := advance (by decide) h8 b_31_8
  have h10 : block 530 525 231 1220 31 0 160 = 2430331377 := advance (by decide) h9 b_31_9
  have h11 : block 530 525 231 1220 31 0 176 = 2584870926 := advance (by decide) h10 b_31_10
  have h12 : block 530 525 231 1220 31 0 192 = 2703907414 := advance (by decide) h11 b_31_11
  have h13 : block 530 525 231 1220 31 0 201 = 2750700901 := advance (by decide) h12 b_31_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (30 + r)) 2 = 5530217111 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (30 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (30 + r)) 1 = 2779516210 := advanceRow h0 row_30
  have h2 : sumTo (fun r => row 530 525 231 1220 (30 + r)) 2 = 5530217111 := advanceRow h1 row_31
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank28
