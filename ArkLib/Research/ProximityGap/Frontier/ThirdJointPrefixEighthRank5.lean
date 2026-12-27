/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 5..5 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank5
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_5_0 : block 530 525 231 1220 5 0 16 = 356042064 := by decide +kernel
private theorem b_5_1 : block 530 525 231 1220 5 16 32 = 337928528 := by decide +kernel
private theorem b_5_2 : block 530 525 231 1220 5 32 48 = 319814992 := by decide +kernel
private theorem b_5_3 : block 530 525 231 1220 5 48 64 = 301702831 := by decide +kernel
private theorem b_5_4 : block 530 525 231 1220 5 64 80 = 283721785 := by decide +kernel
private theorem b_5_5 : block 530 525 231 1220 5 80 96 = 266420680 := by decide +kernel
private theorem b_5_6 : block 530 525 231 1220 5 96 112 = 250874311 := by decide +kernel
private theorem b_5_7 : block 530 525 231 1220 5 112 128 = 238411008 := by decide +kernel
private theorem b_5_8 : block 530 525 231 1220 5 128 144 = 228661984 := by decide +kernel
private theorem b_5_9 : block 530 525 231 1220 5 144 160 = 219810983 := by decide +kernel
private theorem b_5_10 : block 530 525 231 1220 5 160 176 = 209430749 := by decide +kernel
private theorem b_5_11 : block 530 525 231 1220 5 176 192 = 195067144 := by decide +kernel
private theorem b_5_12 : block 530 525 231 1220 5 192 208 = 174239880 := by decide +kernel
private theorem b_5_13 : block 530 525 231 1220 5 208 224 = 144458760 := by decide +kernel
private theorem b_5_14 : block 530 525 231 1220 5 224 227 = 22882600 := by decide +kernel
private theorem row_5 : row 530 525 231 1220 5 = 3549468299 := by
  rw [row_eq_block 530 525 231 1220 5]
  have h0 : block 530 525 231 1220 5 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 5 0 16 = 356042064 := advance (by decide) h0 b_5_0
  have h2 : block 530 525 231 1220 5 0 32 = 693970592 := advance (by decide) h1 b_5_1
  have h3 : block 530 525 231 1220 5 0 48 = 1013785584 := advance (by decide) h2 b_5_2
  have h4 : block 530 525 231 1220 5 0 64 = 1315488415 := advance (by decide) h3 b_5_3
  have h5 : block 530 525 231 1220 5 0 80 = 1599210200 := advance (by decide) h4 b_5_4
  have h6 : block 530 525 231 1220 5 0 96 = 1865630880 := advance (by decide) h5 b_5_5
  have h7 : block 530 525 231 1220 5 0 112 = 2116505191 := advance (by decide) h6 b_5_6
  have h8 : block 530 525 231 1220 5 0 128 = 2354916199 := advance (by decide) h7 b_5_7
  have h9 : block 530 525 231 1220 5 0 144 = 2583578183 := advance (by decide) h8 b_5_8
  have h10 : block 530 525 231 1220 5 0 160 = 2803389166 := advance (by decide) h9 b_5_9
  have h11 : block 530 525 231 1220 5 0 176 = 3012819915 := advance (by decide) h10 b_5_10
  have h12 : block 530 525 231 1220 5 0 192 = 3207887059 := advance (by decide) h11 b_5_11
  have h13 : block 530 525 231 1220 5 0 208 = 3382126939 := advance (by decide) h12 b_5_12
  have h14 : block 530 525 231 1220 5 0 224 = 3526585699 := advance (by decide) h13 b_5_13
  have h15 : block 530 525 231 1220 5 0 227 = 3549468299 := advance (by decide) h14 b_5_14
  exact h15

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (5 + r)) 1 = 3549468299 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (5 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (5 + r)) 1 = 3549468299 := advanceRow h0 row_5
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank5
