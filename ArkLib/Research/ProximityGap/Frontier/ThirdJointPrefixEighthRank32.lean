/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 38..39 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank32
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_38_0 : block 530 525 231 1220 38 0 16 = 300006416 := by decide +kernel
private theorem b_38_1 : block 530 525 231 1220 38 16 32 = 282312776 := by decide +kernel
private theorem b_38_2 : block 530 525 231 1220 38 32 48 = 265989149 := by decide +kernel
private theorem b_38_3 : block 530 525 231 1220 38 48 64 = 251081771 := by decide +kernel
private theorem b_38_4 : block 530 525 231 1220 38 64 80 = 237474312 := by decide +kernel
private theorem b_38_5 : block 530 525 231 1220 38 80 96 = 225144241 := by decide +kernel
private theorem b_38_6 : block 530 525 231 1220 38 96 112 = 214353348 := by decide +kernel
private theorem b_38_7 : block 530 525 231 1220 38 112 128 = 202301913 := by decide +kernel
private theorem b_38_8 : block 530 525 231 1220 38 128 144 = 186045344 := by decide +kernel
private theorem b_38_9 : block 530 525 231 1220 38 144 160 = 163136871 := by decide +kernel
private theorem b_38_10 : block 530 525 231 1220 38 160 176 = 131129757 := by decide +kernel
private theorem b_38_11 : block 530 525 231 1220 38 176 192 = 87569864 := by decide +kernel
private theorem b_38_12 : block 530 525 231 1220 38 192 194 = 7211644 := by decide +kernel
private theorem row_38 : row 530 525 231 1220 38 = 2553757406 := by
  rw [row_eq_block 530 525 231 1220 38]
  have h0 : block 530 525 231 1220 38 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 38 0 16 = 300006416 := advance (by decide) h0 b_38_0
  have h2 : block 530 525 231 1220 38 0 32 = 582319192 := advance (by decide) h1 b_38_1
  have h3 : block 530 525 231 1220 38 0 48 = 848308341 := advance (by decide) h2 b_38_2
  have h4 : block 530 525 231 1220 38 0 64 = 1099390112 := advance (by decide) h3 b_38_3
  have h5 : block 530 525 231 1220 38 0 80 = 1336864424 := advance (by decide) h4 b_38_4
  have h6 : block 530 525 231 1220 38 0 96 = 1562008665 := advance (by decide) h5 b_38_5
  have h7 : block 530 525 231 1220 38 0 112 = 1776362013 := advance (by decide) h6 b_38_6
  have h8 : block 530 525 231 1220 38 0 128 = 1978663926 := advance (by decide) h7 b_38_7
  have h9 : block 530 525 231 1220 38 0 144 = 2164709270 := advance (by decide) h8 b_38_8
  have h10 : block 530 525 231 1220 38 0 160 = 2327846141 := advance (by decide) h9 b_38_9
  have h11 : block 530 525 231 1220 38 0 176 = 2458975898 := advance (by decide) h10 b_38_10
  have h12 : block 530 525 231 1220 38 0 192 = 2546545762 := advance (by decide) h11 b_38_11
  have h13 : block 530 525 231 1220 38 0 194 = 2553757406 := advance (by decide) h12 b_38_12
  exact h13
private theorem b_39_0 : block 530 525 231 1220 39 0 16 = 298316549 := by decide +kernel
private theorem b_39_1 : block 530 525 231 1220 39 16 32 = 280798986 := by decide +kernel
private theorem b_39_2 : block 530 525 231 1220 39 32 48 = 264681183 := by decide +kernel
private theorem b_39_3 : block 530 525 231 1220 39 48 64 = 249925015 := by decide +kernel
private theorem b_39_4 : block 530 525 231 1220 39 64 80 = 236414154 := by decide +kernel
private theorem b_39_5 : block 530 525 231 1220 39 80 96 = 224127411 := by decide +kernel
private theorem b_39_6 : block 530 525 231 1220 39 96 112 = 213266663 := by decide +kernel
private theorem b_39_7 : block 530 525 231 1220 39 112 128 = 200899929 := by decide +kernel
private theorem b_39_8 : block 530 525 231 1220 39 128 144 = 184098592 := by decide +kernel
private theorem b_39_9 : block 530 525 231 1220 39 144 160 = 160415975 := by decide +kernel
private theorem b_39_10 : block 530 525 231 1220 39 160 176 = 127405341 := by decide +kernel
private theorem b_39_11 : block 530 525 231 1220 39 176 192 = 82612552 := by decide +kernel
private theorem b_39_12 : block 530 525 231 1220 39 192 193 = 3363775 := by decide +kernel
private theorem row_39 : row 530 525 231 1220 39 = 2526326125 := by
  rw [row_eq_block 530 525 231 1220 39]
  have h0 : block 530 525 231 1220 39 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 39 0 16 = 298316549 := advance (by decide) h0 b_39_0
  have h2 : block 530 525 231 1220 39 0 32 = 579115535 := advance (by decide) h1 b_39_1
  have h3 : block 530 525 231 1220 39 0 48 = 843796718 := advance (by decide) h2 b_39_2
  have h4 : block 530 525 231 1220 39 0 64 = 1093721733 := advance (by decide) h3 b_39_3
  have h5 : block 530 525 231 1220 39 0 80 = 1330135887 := advance (by decide) h4 b_39_4
  have h6 : block 530 525 231 1220 39 0 96 = 1554263298 := advance (by decide) h5 b_39_5
  have h7 : block 530 525 231 1220 39 0 112 = 1767529961 := advance (by decide) h6 b_39_6
  have h8 : block 530 525 231 1220 39 0 128 = 1968429890 := advance (by decide) h7 b_39_7
  have h9 : block 530 525 231 1220 39 0 144 = 2152528482 := advance (by decide) h8 b_39_8
  have h10 : block 530 525 231 1220 39 0 160 = 2312944457 := advance (by decide) h9 b_39_9
  have h11 : block 530 525 231 1220 39 0 176 = 2440349798 := advance (by decide) h10 b_39_10
  have h12 : block 530 525 231 1220 39 0 192 = 2522962350 := advance (by decide) h11 b_39_11
  have h13 : block 530 525 231 1220 39 0 193 = 2526326125 := advance (by decide) h12 b_39_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (38 + r)) 2 = 5080083531 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (38 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (38 + r)) 1 = 2553757406 := advanceRow h0 row_38
  have h2 : sumTo (fun r => row 530 525 231 1220 (38 + r)) 2 = 5080083531 := advanceRow h1 row_39
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank32
