/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 28..29 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank27
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_28_0 : block 530 525 231 1220 28 0 16 = 316984752 := by decide +kernel
private theorem b_28_1 : block 530 525 231 1220 28 16 32 = 298875605 := by decide +kernel
private theorem b_28_2 : block 530 525 231 1220 28 32 48 = 280958209 := by decide +kernel
private theorem b_28_3 : block 530 525 231 1220 28 48 64 = 264053811 := by decide +kernel
private theorem b_28_4 : block 530 525 231 1220 28 64 80 = 248917172 := by decide +kernel
private theorem b_28_5 : block 530 525 231 1220 28 80 96 = 235590621 := by decide +kernel
private theorem b_28_6 : block 530 525 231 1220 28 96 112 = 224609863 := by decide +kernel
private theorem b_28_7 : block 530 525 231 1220 28 112 128 = 214572313 := by decide +kernel
private theorem b_28_8 : block 530 525 231 1220 28 128 144 = 202637024 := by decide +kernel
private theorem b_28_9 : block 530 525 231 1220 28 144 160 = 186343591 := by decide +kernel
private theorem b_28_10 : block 530 525 231 1220 28 160 176 = 163245277 := by decide +kernel
private theorem b_28_11 : block 530 525 231 1220 28 176 192 = 130887944 := by decide +kernel
private theorem b_28_12 : block 530 525 231 1220 28 192 204 = 69963154 := by decide +kernel
private theorem row_28 : row 530 525 231 1220 28 = 2837639336 := by
  rw [row_eq_block 530 525 231 1220 28]
  have h0 : block 530 525 231 1220 28 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 28 0 16 = 316984752 := advance (by decide) h0 b_28_0
  have h2 : block 530 525 231 1220 28 0 32 = 615860357 := advance (by decide) h1 b_28_1
  have h3 : block 530 525 231 1220 28 0 48 = 896818566 := advance (by decide) h2 b_28_2
  have h4 : block 530 525 231 1220 28 0 64 = 1160872377 := advance (by decide) h3 b_28_3
  have h5 : block 530 525 231 1220 28 0 80 = 1409789549 := advance (by decide) h4 b_28_4
  have h6 : block 530 525 231 1220 28 0 96 = 1645380170 := advance (by decide) h5 b_28_5
  have h7 : block 530 525 231 1220 28 0 112 = 1869990033 := advance (by decide) h6 b_28_6
  have h8 : block 530 525 231 1220 28 0 128 = 2084562346 := advance (by decide) h7 b_28_7
  have h9 : block 530 525 231 1220 28 0 144 = 2287199370 := advance (by decide) h8 b_28_8
  have h10 : block 530 525 231 1220 28 0 160 = 2473542961 := advance (by decide) h9 b_28_9
  have h11 : block 530 525 231 1220 28 0 176 = 2636788238 := advance (by decide) h10 b_28_10
  have h12 : block 530 525 231 1220 28 0 192 = 2767676182 := advance (by decide) h11 b_28_11
  have h13 : block 530 525 231 1220 28 0 204 = 2837639336 := advance (by decide) h12 b_28_12
  exact h13
private theorem b_29_0 : block 530 525 231 1220 29 0 16 = 315286608 := by decide +kernel
private theorem b_29_1 : block 530 525 231 1220 29 16 32 = 297180772 := by decide +kernel
private theorem b_29_2 : block 530 525 231 1220 29 32 48 = 279318008 := by decide +kernel
private theorem b_29_3 : block 530 525 231 1220 29 48 64 = 262621535 := by decide +kernel
private theorem b_29_4 : block 530 525 231 1220 29 64 80 = 247683894 := by decide +kernel
private theorem b_29_5 : block 530 525 231 1220 29 80 96 = 234503071 := by decide +kernel
private theorem b_29_6 : block 530 525 231 1220 29 96 112 = 223607493 := by decide +kernel
private theorem b_29_7 : block 530 525 231 1220 29 112 128 = 213461529 := by decide +kernel
private theorem b_29_8 : block 530 525 231 1220 29 128 144 = 201186272 := by decide +kernel
private theorem b_29_9 : block 530 525 231 1220 29 144 160 = 184323495 := by decide +kernel
private theorem b_29_10 : block 530 525 231 1220 29 160 176 = 160426461 := by decide +kernel
private theorem b_29_11 : block 530 525 231 1220 29 176 192 = 127041032 := by decide +kernel
private theorem b_29_12 : block 530 525 231 1220 29 192 203 = 61856080 := by decide +kernel
private theorem row_29 : row 530 525 231 1220 29 = 2808496250 := by
  rw [row_eq_block 530 525 231 1220 29]
  have h0 : block 530 525 231 1220 29 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 29 0 16 = 315286608 := advance (by decide) h0 b_29_0
  have h2 : block 530 525 231 1220 29 0 32 = 612467380 := advance (by decide) h1 b_29_1
  have h3 : block 530 525 231 1220 29 0 48 = 891785388 := advance (by decide) h2 b_29_2
  have h4 : block 530 525 231 1220 29 0 64 = 1154406923 := advance (by decide) h3 b_29_3
  have h5 : block 530 525 231 1220 29 0 80 = 1402090817 := advance (by decide) h4 b_29_4
  have h6 : block 530 525 231 1220 29 0 96 = 1636593888 := advance (by decide) h5 b_29_5
  have h7 : block 530 525 231 1220 29 0 112 = 1860201381 := advance (by decide) h6 b_29_6
  have h8 : block 530 525 231 1220 29 0 128 = 2073662910 := advance (by decide) h7 b_29_7
  have h9 : block 530 525 231 1220 29 0 144 = 2274849182 := advance (by decide) h8 b_29_8
  have h10 : block 530 525 231 1220 29 0 160 = 2459172677 := advance (by decide) h9 b_29_9
  have h11 : block 530 525 231 1220 29 0 176 = 2619599138 := advance (by decide) h10 b_29_10
  have h12 : block 530 525 231 1220 29 0 192 = 2746640170 := advance (by decide) h11 b_29_11
  have h13 : block 530 525 231 1220 29 0 203 = 2808496250 := advance (by decide) h12 b_29_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (28 + r)) 2 = 5646135586 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (28 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (28 + r)) 1 = 2837639336 := advanceRow h0 row_28
  have h2 : sumTo (fun r => row 530 525 231 1220 (28 + r)) 2 = 5646135586 := advanceRow h1 row_29
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank27
