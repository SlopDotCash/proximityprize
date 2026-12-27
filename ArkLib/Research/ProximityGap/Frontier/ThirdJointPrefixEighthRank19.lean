/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 19..19 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank19
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_19_0 : block 530 525 231 1220 19 0 16 = 332268048 := by decide +kernel
private theorem b_19_1 : block 530 525 231 1220 19 16 32 = 314154512 := by decide +kernel
private theorem b_19_2 : block 530 525 231 1220 19 32 48 = 296051740 := by decide +kernel
private theorem b_19_3 : block 530 525 231 1220 19 48 64 = 278209447 := by decide +kernel
private theorem b_19_4 : block 530 525 231 1220 19 64 80 = 261279250 := by decide +kernel
private theorem b_19_5 : block 530 525 231 1220 19 80 96 = 246190731 := by decide +kernel
private theorem b_19_6 : block 530 525 231 1220 19 96 112 = 233879173 := by decide +kernel
private theorem b_19_7 : block 530 525 231 1220 19 112 128 = 223917529 := by decide +kernel
private theorem b_19_8 : block 530 525 231 1220 19 128 144 = 214120352 := by decide +kernel
private theorem b_19_9 : block 530 525 231 1220 19 144 160 = 202029415 := by decide +kernel
private theorem b_19_10 : block 530 525 231 1220 19 160 176 = 185197981 := by decide +kernel
private theorem b_19_11 : block 530 525 231 1220 19 176 192 = 161171912 := by decide +kernel
private theorem b_19_12 : block 530 525 231 1220 19 192 208 = 127470920 := by decide +kernel
private theorem b_19_13 : block 530 525 231 1220 19 208 213 = 31067915 := by decide +kernel
private theorem row_19 : row 530 525 231 1220 19 = 3107008925 := by
  rw [row_eq_block 530 525 231 1220 19]
  have h0 : block 530 525 231 1220 19 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 19 0 16 = 332268048 := advance (by decide) h0 b_19_0
  have h2 : block 530 525 231 1220 19 0 32 = 646422560 := advance (by decide) h1 b_19_1
  have h3 : block 530 525 231 1220 19 0 48 = 942474300 := advance (by decide) h2 b_19_2
  have h4 : block 530 525 231 1220 19 0 64 = 1220683747 := advance (by decide) h3 b_19_3
  have h5 : block 530 525 231 1220 19 0 80 = 1481962997 := advance (by decide) h4 b_19_4
  have h6 : block 530 525 231 1220 19 0 96 = 1728153728 := advance (by decide) h5 b_19_5
  have h7 : block 530 525 231 1220 19 0 112 = 1962032901 := advance (by decide) h6 b_19_6
  have h8 : block 530 525 231 1220 19 0 128 = 2185950430 := advance (by decide) h7 b_19_7
  have h9 : block 530 525 231 1220 19 0 144 = 2400070782 := advance (by decide) h8 b_19_8
  have h10 : block 530 525 231 1220 19 0 160 = 2602100197 := advance (by decide) h9 b_19_9
  have h11 : block 530 525 231 1220 19 0 176 = 2787298178 := advance (by decide) h10 b_19_10
  have h12 : block 530 525 231 1220 19 0 192 = 2948470090 := advance (by decide) h11 b_19_11
  have h13 : block 530 525 231 1220 19 0 208 = 3075941010 := advance (by decide) h12 b_19_12
  have h14 : block 530 525 231 1220 19 0 213 = 3107008925 := advance (by decide) h13 b_19_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (19 + r)) 1 = 3107008925 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (19 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (19 + r)) 1 = 3107008925 := advanceRow h0 row_19
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank19
