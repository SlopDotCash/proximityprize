/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 25..25 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank25
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_25_0 : block 530 525 231 1220 25 0 16 = 322079184 := by decide +kernel
private theorem b_25_1 : block 530 525 231 1220 25 16 32 = 303966038 := by decide +kernel
private theorem b_25_2 : block 530 525 231 1220 25 32 48 = 285946432 := by decide +kernel
private theorem b_25_3 : block 530 525 231 1220 25 48 64 = 268561215 := by decide +kernel
private theorem b_25_4 : block 530 525 231 1220 25 64 80 = 252770606 := by decide +kernel
private theorem b_25_5 : block 530 525 231 1220 25 80 96 = 238945431 := by decide +kernel
private theorem b_25_6 : block 530 525 231 1220 25 96 112 = 227630495 := by decide +kernel
private theorem b_25_7 : block 530 525 231 1220 25 112 128 = 217796249 := by decide +kernel
private theorem b_25_8 : block 530 525 231 1220 25 128 144 = 206757984 := by decide +kernel
private theorem b_25_9 : block 530 525 231 1220 25 144 160 = 192049703 := by decide +kernel
private theorem b_25_10 : block 530 525 231 1220 25 160 176 = 171224669 := by decide +kernel
private theorem b_25_11 : block 530 525 231 1220 25 176 192 = 141828744 := by decide +kernel
private theorem b_25_12 : block 530 525 231 1220 25 192 207 = 96473960 := by decide +kernel
private theorem row_25 : row 530 525 231 1220 25 = 2926030710 := by
  rw [row_eq_block 530 525 231 1220 25]
  have h0 : block 530 525 231 1220 25 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 25 0 16 = 322079184 := advance (by decide) h0 b_25_0
  have h2 : block 530 525 231 1220 25 0 32 = 626045222 := advance (by decide) h1 b_25_1
  have h3 : block 530 525 231 1220 25 0 48 = 911991654 := advance (by decide) h2 b_25_2
  have h4 : block 530 525 231 1220 25 0 64 = 1180552869 := advance (by decide) h3 b_25_3
  have h5 : block 530 525 231 1220 25 0 80 = 1433323475 := advance (by decide) h4 b_25_4
  have h6 : block 530 525 231 1220 25 0 96 = 1672268906 := advance (by decide) h5 b_25_5
  have h7 : block 530 525 231 1220 25 0 112 = 1899899401 := advance (by decide) h6 b_25_6
  have h8 : block 530 525 231 1220 25 0 128 = 2117695650 := advance (by decide) h7 b_25_7
  have h9 : block 530 525 231 1220 25 0 144 = 2324453634 := advance (by decide) h8 b_25_8
  have h10 : block 530 525 231 1220 25 0 160 = 2516503337 := advance (by decide) h9 b_25_9
  have h11 : block 530 525 231 1220 25 0 176 = 2687728006 := advance (by decide) h10 b_25_10
  have h12 : block 530 525 231 1220 25 0 192 = 2829556750 := advance (by decide) h11 b_25_11
  have h13 : block 530 525 231 1220 25 0 207 = 2926030710 := advance (by decide) h12 b_25_12
  exact h13

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (25 + r)) 1 = 2926030710 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (25 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (25 + r)) 1 = 2926030710 := advanceRow h0 row_25
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank25
