/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 32..33 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank29
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_32_0 : block 530 525 231 1220 32 0 16 = 310192176 := by decide +kernel
private theorem b_32_1 : block 530 525 231 1220 32 16 32 = 292107625 := by decide +kernel
private theorem b_32_2 : block 530 525 231 1220 32 32 48 = 274550609 := by decide +kernel
private theorem b_32_3 : block 530 525 231 1220 32 48 64 = 258520931 := by decide +kernel
private theorem b_32_4 : block 530 525 231 1220 32 64 80 = 244118844 := by decide +kernel
private theorem b_32_5 : block 530 525 231 1220 32 80 96 = 231313765 := by decide +kernel
private theorem b_32_6 : block 530 525 231 1220 32 96 112 = 220590287 := by decide +kernel
private theorem b_32_7 : block 530 525 231 1220 32 112 128 = 209995673 := by decide +kernel
private theorem b_32_8 : block 530 525 231 1220 32 128 144 = 196577632 := by decide +kernel
private theorem b_32_9 : block 530 525 231 1220 32 144 160 = 177883943 := by decide +kernel
private theorem b_32_10 : block 530 525 231 1220 32 160 176 = 151467869 := by decide +kernel
private theorem b_32_11 : block 530 525 231 1220 32 176 192 = 114875272 := by decide +kernel
private theorem b_32_12 : block 530 525 231 1220 32 192 200 = 39857428 := by decide +kernel
private theorem row_32 : row 530 525 231 1220 32 = 2722052054 := by
  rw [row_eq_block 530 525 231 1220 32]
  have h0 : block 530 525 231 1220 32 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 32 0 16 = 310192176 := advance (by decide) h0 b_32_0
  have h2 : block 530 525 231 1220 32 0 32 = 602299801 := advance (by decide) h1 b_32_1
  have h3 : block 530 525 231 1220 32 0 48 = 876850410 := advance (by decide) h2 b_32_2
  have h4 : block 530 525 231 1220 32 0 64 = 1135371341 := advance (by decide) h3 b_32_3
  have h5 : block 530 525 231 1220 32 0 80 = 1379490185 := advance (by decide) h4 b_32_4
  have h6 : block 530 525 231 1220 32 0 96 = 1610803950 := advance (by decide) h5 b_32_5
  have h7 : block 530 525 231 1220 32 0 112 = 1831394237 := advance (by decide) h6 b_32_6
  have h8 : block 530 525 231 1220 32 0 128 = 2041389910 := advance (by decide) h7 b_32_7
  have h9 : block 530 525 231 1220 32 0 144 = 2237967542 := advance (by decide) h8 b_32_8
  have h10 : block 530 525 231 1220 32 0 160 = 2415851485 := advance (by decide) h9 b_32_9
  have h11 : block 530 525 231 1220 32 0 176 = 2567319354 := advance (by decide) h10 b_32_10
  have h12 : block 530 525 231 1220 32 0 192 = 2682194626 := advance (by decide) h11 b_32_11
  have h13 : block 530 525 231 1220 32 0 200 = 2722052054 := advance (by decide) h12 b_32_12
  exact h13
private theorem b_33_0 : block 530 525 231 1220 33 0 16 = 308494033 := by decide +kernel
private theorem b_33_1 : block 530 525 231 1220 33 16 32 = 290423014 := by decide +kernel
private theorem b_33_2 : block 530 525 231 1220 33 32 48 = 273032019 := by decide +kernel
private theorem b_33_3 : block 530 525 231 1220 33 48 64 = 257214991 := by decide +kernel
private theorem b_33_4 : block 530 525 231 1220 33 64 80 = 242970942 := by decide +kernel
private theorem b_33_5 : block 530 525 231 1220 33 80 96 = 230270631 := by decide +kernel
private theorem b_33_6 : block 530 525 231 1220 33 96 112 = 219575443 := by decide +kernel
private theorem b_33_7 : block 530 525 231 1220 33 112 128 = 208789913 := by decide +kernel
private theorem b_33_8 : block 530 525 231 1220 33 128 144 = 194949984 := by decide +kernel
private theorem b_33_9 : block 530 525 231 1220 33 144 160 = 175605031 := by decide +kernel
private theorem b_33_10 : block 530 525 231 1220 33 160 176 = 148308317 := by decide +kernel
private theorem b_33_11 : block 530 525 231 1220 33 176 192 = 110605704 := by decide +kernel
private theorem b_33_12 : block 530 525 231 1220 33 192 199 = 33331424 := by decide +kernel
private theorem row_33 : row 530 525 231 1220 33 = 2693571446 := by
  rw [row_eq_block 530 525 231 1220 33]
  have h0 : block 530 525 231 1220 33 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 33 0 16 = 308494033 := advance (by decide) h0 b_33_0
  have h2 : block 530 525 231 1220 33 0 32 = 598917047 := advance (by decide) h1 b_33_1
  have h3 : block 530 525 231 1220 33 0 48 = 871949066 := advance (by decide) h2 b_33_2
  have h4 : block 530 525 231 1220 33 0 64 = 1129164057 := advance (by decide) h3 b_33_3
  have h5 : block 530 525 231 1220 33 0 80 = 1372134999 := advance (by decide) h4 b_33_4
  have h6 : block 530 525 231 1220 33 0 96 = 1602405630 := advance (by decide) h5 b_33_5
  have h7 : block 530 525 231 1220 33 0 112 = 1821981073 := advance (by decide) h6 b_33_6
  have h8 : block 530 525 231 1220 33 0 128 = 2030770986 := advance (by decide) h7 b_33_7
  have h9 : block 530 525 231 1220 33 0 144 = 2225720970 := advance (by decide) h8 b_33_8
  have h10 : block 530 525 231 1220 33 0 160 = 2401326001 := advance (by decide) h9 b_33_9
  have h11 : block 530 525 231 1220 33 0 176 = 2549634318 := advance (by decide) h10 b_33_10
  have h12 : block 530 525 231 1220 33 0 192 = 2660240022 := advance (by decide) h11 b_33_11
  have h13 : block 530 525 231 1220 33 0 199 = 2693571446 := advance (by decide) h12 b_33_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (32 + r)) 2 = 5415623500 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (32 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (32 + r)) 1 = 2722052054 := advanceRow h0 row_32
  have h2 : sumTo (fun r => row 530 525 231 1220 (32 + r)) 2 = 5415623500 := advanceRow h1 row_33
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank29
