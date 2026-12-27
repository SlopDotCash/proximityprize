/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 12..12 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank12
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_12_0 : block 530 525 231 1220 12 0 16 = 344155056 := by decide +kernel
private theorem b_12_1 : block 530 525 231 1220 12 16 32 = 326041520 := by decide +kernel
private theorem b_12_2 : block 530 525 231 1220 12 32 48 = 307927989 := by decide +kernel
private theorem b_12_3 : block 530 525 231 1220 12 48 64 = 289860919 := by decide +kernel
private theorem b_12_4 : block 530 525 231 1220 12 64 80 = 272247721 := by decide +kernel
private theorem b_12_5 : block 530 525 231 1220 12 80 96 = 255815120 := by decide +kernel
private theorem b_12_6 : block 530 525 231 1220 12 96 112 = 241884407 := by decide +kernel
private theorem b_12_7 : block 530 525 231 1220 12 112 128 = 230943513 := by decide +kernel
private theorem b_12_8 : block 530 525 231 1220 12 128 144 = 221662432 := by decide +kernel
private theorem b_12_9 : block 530 525 231 1220 12 144 160 = 211693223 := by decide +kernel
private theorem b_12_10 : block 530 525 231 1220 12 160 176 = 198589149 := by decide +kernel
private theorem b_12_11 : block 530 525 231 1220 12 176 192 = 179896072 := by decide +kernel
private theorem b_12_12 : block 530 525 231 1220 12 192 208 = 153133704 := by decide +kernel
private theorem b_12_13 : block 530 525 231 1220 12 208 220 = 91028914 := by decide +kernel
private theorem row_12 : row 530 525 231 1220 12 = 3324879739 := by
  rw [row_eq_block 530 525 231 1220 12]
  have h0 : block 530 525 231 1220 12 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 12 0 16 = 344155056 := advance (by decide) h0 b_12_0
  have h2 : block 530 525 231 1220 12 0 32 = 670196576 := advance (by decide) h1 b_12_1
  have h3 : block 530 525 231 1220 12 0 48 = 978124565 := advance (by decide) h2 b_12_2
  have h4 : block 530 525 231 1220 12 0 64 = 1267985484 := advance (by decide) h3 b_12_3
  have h5 : block 530 525 231 1220 12 0 80 = 1540233205 := advance (by decide) h4 b_12_4
  have h6 : block 530 525 231 1220 12 0 96 = 1796048325 := advance (by decide) h5 b_12_5
  have h7 : block 530 525 231 1220 12 0 112 = 2037932732 := advance (by decide) h6 b_12_6
  have h8 : block 530 525 231 1220 12 0 128 = 2268876245 := advance (by decide) h7 b_12_7
  have h9 : block 530 525 231 1220 12 0 144 = 2490538677 := advance (by decide) h8 b_12_8
  have h10 : block 530 525 231 1220 12 0 160 = 2702231900 := advance (by decide) h9 b_12_9
  have h11 : block 530 525 231 1220 12 0 176 = 2900821049 := advance (by decide) h10 b_12_10
  have h12 : block 530 525 231 1220 12 0 192 = 3080717121 := advance (by decide) h11 b_12_11
  have h13 : block 530 525 231 1220 12 0 208 = 3233850825 := advance (by decide) h12 b_12_12
  have h14 : block 530 525 231 1220 12 0 220 = 3324879739 := advance (by decide) h13 b_12_13
  exact h14

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (12 + r)) 1 = 3324879739 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (12 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (12 + r)) 1 = 3324879739 := advanceRow h0 row_12
  exact h1

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank12
