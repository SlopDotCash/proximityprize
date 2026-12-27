/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 16..16 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank16
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_16_0 : block 530 525 231 1220 16 0 16 = 337362480 := by decide +kernel
private theorem b_16_1 : block 530 525 231 1220 16 16 32 = 319248944 := by decide +kernel
private theorem b_16_2 : block 530 525 231 1220 16 32 48 = 301137193 := by decide +kernel
private theorem b_16_3 : block 530 525 231 1220 16 48 64 = 283167223 := by decide +kernel
private theorem b_16_4 : block 530 525 231 1220 16 64 80 = 265898089 := by decide +kernel
private theorem b_16_5 : block 530 525 231 1220 16 80 96 = 250153797 := by decide +kernel
private theorem b_16_6 : block 530 525 231 1220 16 96 112 = 237191999 := by decide +kernel
private theorem b_16_7 : block 530 525 231 1220 16 112 128 = 226911641 := by decide +kernel
private theorem b_16_8 : block 530 525 231 1220 16 128 144 = 217458528 := by decide +kernel
private theorem b_16_9 : block 530 525 231 1220 16 144 160 = 206399783 := by decide +kernel
private theorem b_16_10 : block 530 525 231 1220 16 160 176 = 191288669 := by decide +kernel
private theorem b_16_11 : block 530 525 231 1220 16 176 192 = 169671048 := by decide +kernel
private theorem b_16_12 : block 530 525 231 1220 16 192 208 = 139066632 := by decide +kernel
private theorem b_16_13 : block 530 525 231 1220 16 208 216 = 54567380 := by decide +kernel
private theorem row_16 : row 530 525 231 1220 16 = 3199523406 := by
  rw [row_eq_block 530 525 231 1220 16]
  have h0 : block 530 525 231 1220 16 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 16 0 16 = 337362480 := advance (by decide) h0 b_16_0
  have h2 : block 530 525 231 1220 16 0 32 = 656611424 := advance (by decide) h1 b_16_1
  have h3 : block 530 525 231 1220 16 0 48 = 957748617 := advance (by decide) h2 b_16_2
  have h4 : block 530 525 231 1220 16 0 64 = 1240915840 := advance (by decide) h3 b_16_3
  have h5 : block 530 525 231 1220 16 0 80 = 1506813929 := advance (by decide) h4 b_16_4
  have h6 : block 530 525 231 1220 16 0 96 = 1756967726 := advance (by decide) h5 b_16_5
  have h7 : block 530 525 231 1220 16 0 112 = 1994159725 := advance (by decide) h6 b_16_6
  have h8 : block 530 525 231 1220 16 0 128 = 2221071366 := advance (by decide) h7 b_16_7
  have h9 : block 530 525 231 1220 16 0 144 = 2438529894 := advance (by decide) h8 b_16_8
  have h10 : block 530 525 231 1220 16 0 160 = 2644929677 := advance (by decide) h9 b_16_9
  have h11 : block 530 525 231 1220 16 0 176 = 2836218346 := advance (by decide) h10 b_16_10
  have h12 : block 530 525 231 1220 16 0 192 = 3005889394 := advance (by decide) h11 b_16_11
  have h13 : block 530 525 231 1220 16 0 208 = 3144956026 := advance (by decide) h12 b_16_12
  have h14 : block 530 525 231 1220 16 0 216 = 3199523406 := advance (by decide) h13 b_16_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (16 + r)) 1 = 3199523406 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (16 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (16 + r)) 1 = 3199523406 := advanceRow h0 row_16
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank16
