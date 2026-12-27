/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 0..0 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank0
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_0_0 : block 530 525 231 1220 0 0 16 = 364532784 := by decide +kernel
private theorem b_0_1 : block 530 525 231 1220 0 16 32 = 346419248 := by decide +kernel
private theorem b_0_2 : block 530 525 231 1220 0 32 48 = 328305712 := by decide +kernel
private theorem b_0_3 : block 530 525 231 1220 0 48 64 = 310192176 := by decide +kernel
private theorem b_0_4 : block 530 525 231 1220 0 64 80 = 292107625 := by decide +kernel
private theorem b_0_5 : block 530 525 231 1220 0 80 96 = 274401584 := by decide +kernel
private theorem b_0_6 : block 530 525 231 1220 0 96 112 = 257908647 := by decide +kernel
private theorem b_0_7 : block 530 525 231 1220 0 112 128 = 244245033 := by decide +kernel
private theorem b_0_8 : block 530 525 231 1220 0 128 144 = 233669934 := by decide +kernel
private theorem b_0_9 : block 530 525 231 1220 0 144 160 = 225003303 := by decide +kernel
private theorem b_0_10 : block 530 525 231 1220 0 160 176 = 215954269 := by decide +kernel
private theorem b_0_11 : block 530 525 231 1220 0 176 192 = 204068744 := by decide +kernel
private theorem b_0_12 : block 530 525 231 1220 0 192 208 = 186866440 := by decide +kernel
private theorem b_0_13 : block 530 525 231 1220 0 208 224 = 161857160 := by decide +kernel
private theorem b_0_14 : block 530 525 231 1220 0 224 232 = 68429460 := by decide +kernel
private theorem row_0 : row 530 525 231 1220 0 = 3713962119 := by
  rw [row_eq_block 530 525 231 1220 0]
  have h0 : block 530 525 231 1220 0 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 0 0 16 = 364532784 := advance (by decide) h0 b_0_0
  have h2 : block 530 525 231 1220 0 0 32 = 710952032 := advance (by decide) h1 b_0_1
  have h3 : block 530 525 231 1220 0 0 48 = 1039257744 := advance (by decide) h2 b_0_2
  have h4 : block 530 525 231 1220 0 0 64 = 1349449920 := advance (by decide) h3 b_0_3
  have h5 : block 530 525 231 1220 0 0 80 = 1641557545 := advance (by decide) h4 b_0_4
  have h6 : block 530 525 231 1220 0 0 96 = 1915959129 := advance (by decide) h5 b_0_5
  have h7 : block 530 525 231 1220 0 0 112 = 2173867776 := advance (by decide) h6 b_0_6
  have h8 : block 530 525 231 1220 0 0 128 = 2418112809 := advance (by decide) h7 b_0_7
  have h9 : block 530 525 231 1220 0 0 144 = 2651782743 := advance (by decide) h8 b_0_8
  have h10 : block 530 525 231 1220 0 0 160 = 2876786046 := advance (by decide) h9 b_0_9
  have h11 : block 530 525 231 1220 0 0 176 = 3092740315 := advance (by decide) h10 b_0_10
  have h12 : block 530 525 231 1220 0 0 192 = 3296809059 := advance (by decide) h11 b_0_11
  have h13 : block 530 525 231 1220 0 0 208 = 3483675499 := advance (by decide) h12 b_0_12
  have h14 : block 530 525 231 1220 0 0 224 = 3645532659 := advance (by decide) h13 b_0_13
  have h15 : block 530 525 231 1220 0 0 232 = 3713962119 := advance (by decide) h14 b_0_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (0 + r)) 1 = 3713962119 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (0 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (0 + r)) 1 = 3713962119 := advanceRow h0 row_0
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank0
