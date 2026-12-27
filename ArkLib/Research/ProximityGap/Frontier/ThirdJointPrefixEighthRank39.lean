/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 52..53 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank39
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_52_0 : block 530 525 231 1220 52 0 16 = 279470803 := by decide +kernel
private theorem b_52_1 : block 530 525 231 1220 52 16 32 = 264328740 := by decide +kernel
private theorem b_52_2 : block 530 525 231 1220 52 32 48 = 249954809 := by decide +kernel
private theorem b_52_3 : block 530 525 231 1220 52 48 64 = 236232531 := by decide +kernel
private theorem b_52_4 : block 530 525 231 1220 52 64 80 = 223045604 := by decide +kernel
private theorem b_52_5 : block 530 525 231 1220 52 80 96 = 210345669 := by decide +kernel
private theorem b_52_6 : block 530 525 231 1220 52 96 112 = 196805543 := by decide +kernel
private theorem b_52_7 : block 530 525 231 1220 52 112 128 = 178475033 := by decide +kernel
private theorem b_52_8 : block 530 525 231 1220 52 128 144 = 152728032 := by decide +kernel
private theorem b_52_9 : block 530 525 231 1220 52 144 160 = 117117863 := by decide +kernel
private theorem b_52_10 : block 530 525 231 1220 52 160 176 = 69197789 := by decide +kernel
private theorem b_52_11 : block 530 525 231 1220 52 176 180 = 8136110 := by decide +kernel
private theorem row_52 : row 530 525 231 1220 52 = 2185838526 := by
  rw [row_eq_block 530 525 231 1220 52]
  have h0 : block 530 525 231 1220 52 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 52 0 16 = 279470803 := advance (by decide) h0 b_52_0
  have h2 : block 530 525 231 1220 52 0 32 = 543799543 := advance (by decide) h1 b_52_1
  have h3 : block 530 525 231 1220 52 0 48 = 793754352 := advance (by decide) h2 b_52_2
  have h4 : block 530 525 231 1220 52 0 64 = 1029986883 := advance (by decide) h3 b_52_3
  have h5 : block 530 525 231 1220 52 0 80 = 1253032487 := advance (by decide) h4 b_52_4
  have h6 : block 530 525 231 1220 52 0 96 = 1463378156 := advance (by decide) h5 b_52_5
  have h7 : block 530 525 231 1220 52 0 112 = 1660183699 := advance (by decide) h6 b_52_6
  have h8 : block 530 525 231 1220 52 0 128 = 1838658732 := advance (by decide) h7 b_52_7
  have h9 : block 530 525 231 1220 52 0 144 = 1991386764 := advance (by decide) h8 b_52_8
  have h10 : block 530 525 231 1220 52 0 160 = 2108504627 := advance (by decide) h9 b_52_9
  have h11 : block 530 525 231 1220 52 0 176 = 2177702416 := advance (by decide) h10 b_52_10
  have h12 : block 530 525 231 1220 52 0 180 = 2185838526 := advance (by decide) h11 b_52_11
  exact h12
private theorem b_53_0 : block 530 525 231 1220 53 0 16 = 278286591 := by decide +kernel
private theorem b_53_1 : block 530 525 231 1220 53 16 32 = 263261606 := by decide +kernel
private theorem b_53_2 : block 530 525 231 1220 53 32 48 = 248950139 := by decide +kernel
private theorem b_53_3 : block 530 525 231 1220 53 48 64 = 235235711 := by decide +kernel
private theorem b_53_4 : block 530 525 231 1220 53 64 80 = 222002022 := by decide +kernel
private theorem b_53_5 : block 530 525 231 1220 53 80 96 = 209188249 := by decide +kernel
private theorem b_53_6 : block 530 525 231 1220 53 96 112 = 195296935 := by decide +kernel
private theorem b_53_7 : block 530 525 231 1220 53 112 128 = 176364313 := by decide +kernel
private theorem b_53_8 : block 530 525 231 1220 53 128 144 = 149785824 := by decide +kernel
private theorem b_53_9 : block 530 525 231 1220 53 144 160 = 113114791 := by decide +kernel
private theorem b_53_10 : block 530 525 231 1220 53 160 176 = 63904477 := by decide +kernel
private theorem b_53_11 : block 530 525 231 1220 53 176 179 = 5327248 := by decide +kernel
private theorem row_53 : row 530 525 231 1220 53 = 2160717906 := by
  rw [row_eq_block 530 525 231 1220 53]
  have h0 : block 530 525 231 1220 53 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 53 0 16 = 278286591 := advance (by decide) h0 b_53_0
  have h2 : block 530 525 231 1220 53 0 32 = 541548197 := advance (by decide) h1 b_53_1
  have h3 : block 530 525 231 1220 53 0 48 = 790498336 := advance (by decide) h2 b_53_2
  have h4 : block 530 525 231 1220 53 0 64 = 1025734047 := advance (by decide) h3 b_53_3
  have h5 : block 530 525 231 1220 53 0 80 = 1247736069 := advance (by decide) h4 b_53_4
  have h6 : block 530 525 231 1220 53 0 96 = 1456924318 := advance (by decide) h5 b_53_5
  have h7 : block 530 525 231 1220 53 0 112 = 1652221253 := advance (by decide) h6 b_53_6
  have h8 : block 530 525 231 1220 53 0 128 = 1828585566 := advance (by decide) h7 b_53_7
  have h9 : block 530 525 231 1220 53 0 144 = 1978371390 := advance (by decide) h8 b_53_8
  have h10 : block 530 525 231 1220 53 0 160 = 2091486181 := advance (by decide) h9 b_53_9
  have h11 : block 530 525 231 1220 53 0 176 = 2155390658 := advance (by decide) h10 b_53_10
  have h12 : block 530 525 231 1220 53 0 179 = 2160717906 := advance (by decide) h11 b_53_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (52 + r)) 2 = 4346556432 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (52 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (52 + r)) 1 = 2185838526 := advanceRow h0 row_52
  have h2 : sumTo (fun r => row 530 525 231 1220 (52 + r)) 2 = 4346556432 := advanceRow h1 row_53
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank39
