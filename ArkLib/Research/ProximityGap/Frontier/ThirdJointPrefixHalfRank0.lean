/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 0..1 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank0
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_0_0 : block 598 353 152 775 0 0 16 = 372780231 := by decide +kernel
private theorem b_0_1 : block 598 353 152 775 0 16 32 = 355026652 := by decide +kernel
private theorem b_0_2 : block 598 353 152 775 0 32 48 = 336848469 := by decide +kernel
private theorem b_0_3 : block 598 353 152 775 0 48 64 = 318367391 := by decide +kernel
private theorem b_0_4 : block 598 353 152 775 0 64 80 = 301360171 := by decide +kernel
private theorem b_0_5 : block 598 353 152 775 0 80 96 = 284444465 := by decide +kernel
private theorem b_0_6 : block 598 353 152 775 0 96 112 = 261937871 := by decide +kernel
private theorem b_0_7 : block 598 353 152 775 0 112 128 = 230924280 := by decide +kernel
private theorem b_0_8 : block 598 353 152 775 0 128 144 = 188938424 := by decide +kernel
private theorem b_0_9 : block 598 353 152 775 0 144 153 = 82879837 := by decide +kernel
private theorem row_0 : row 598 353 152 775 0 = 2733507791 := by
  rw [row_eq_block 598 353 152 775 0]
  have h0 : block 598 353 152 775 0 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 0 0 16 = 372780231 := advance (by decide) h0 b_0_0
  have h2 : block 598 353 152 775 0 0 32 = 727806883 := advance (by decide) h1 b_0_1
  have h3 : block 598 353 152 775 0 0 48 = 1064655352 := advance (by decide) h2 b_0_2
  have h4 : block 598 353 152 775 0 0 64 = 1383022743 := advance (by decide) h3 b_0_3
  have h5 : block 598 353 152 775 0 0 80 = 1684382914 := advance (by decide) h4 b_0_4
  have h6 : block 598 353 152 775 0 0 96 = 1968827379 := advance (by decide) h5 b_0_5
  have h7 : block 598 353 152 775 0 0 112 = 2230765250 := advance (by decide) h6 b_0_6
  have h8 : block 598 353 152 775 0 0 128 = 2461689530 := advance (by decide) h7 b_0_7
  have h9 : block 598 353 152 775 0 0 144 = 2650627954 := advance (by decide) h8 b_0_8
  have h10 : block 598 353 152 775 0 0 153 = 2733507791 := advance (by decide) h9 b_0_9
  exact h10
private theorem b_1_0 : block 598 353 152 775 1 0 16 = 371873161 := by decide +kernel
private theorem b_1_1 : block 598 353 152 775 1 16 32 = 354022046 := by decide +kernel
private theorem b_1_2 : block 598 353 152 775 1 32 48 = 335693761 := by decide +kernel
private theorem b_1_3 : block 598 353 152 775 1 48 64 = 317011545 := by decide +kernel
private theorem b_1_4 : block 598 353 152 775 1 64 80 = 299759567 := by decide +kernel
private theorem b_1_5 : block 598 353 152 775 1 80 96 = 282370161 := by decide +kernel
private theorem b_1_6 : block 598 353 152 775 1 96 112 = 259117839 := by decide +kernel
private theorem b_1_7 : block 598 353 152 775 1 112 128 = 227131192 := by decide +kernel
private theorem b_1_8 : block 598 353 152 775 1 128 144 = 183944952 := by decide +kernel
private theorem b_1_9 : block 598 353 152 775 1 144 152 = 71599990 := by decide +kernel
private theorem row_1 : row 598 353 152 775 1 = 2702524214 := by
  rw [row_eq_block 598 353 152 775 1]
  have h0 : block 598 353 152 775 1 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 1 0 16 = 371873161 := advance (by decide) h0 b_1_0
  have h2 : block 598 353 152 775 1 0 32 = 725895207 := advance (by decide) h1 b_1_1
  have h3 : block 598 353 152 775 1 0 48 = 1061588968 := advance (by decide) h2 b_1_2
  have h4 : block 598 353 152 775 1 0 64 = 1378600513 := advance (by decide) h3 b_1_3
  have h5 : block 598 353 152 775 1 0 80 = 1678360080 := advance (by decide) h4 b_1_4
  have h6 : block 598 353 152 775 1 0 96 = 1960730241 := advance (by decide) h5 b_1_5
  have h7 : block 598 353 152 775 1 0 112 = 2219848080 := advance (by decide) h6 b_1_6
  have h8 : block 598 353 152 775 1 0 128 = 2446979272 := advance (by decide) h7 b_1_7
  have h9 : block 598 353 152 775 1 0 144 = 2630924224 := advance (by decide) h8 b_1_8
  have h10 : block 598 353 152 775 1 0 152 = 2702524214 := advance (by decide) h9 b_1_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (0 + r)) 2 = 5436032005 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (0 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (0 + r)) 1 = 2733507791 := advanceRow h0 row_0
  have h2 : sumTo (fun r => row 598 353 152 775 (0 + r)) 2 = 5436032005 := advanceRow h1 row_1
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank0
