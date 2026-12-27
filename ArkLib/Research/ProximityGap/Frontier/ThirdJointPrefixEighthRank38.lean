/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 50..51 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank38
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_50_0 : block 530 525 231 1220 50 0 16 = 281940795 := by decide +kernel
private theorem b_50_1 : block 530 525 231 1220 50 16 32 = 266533856 := by decide +kernel
private theorem b_50_2 : block 530 525 231 1220 50 32 48 = 252004277 := by decide +kernel
private theorem b_50_3 : block 530 525 231 1220 50 48 64 = 238235579 := by decide +kernel
private theorem b_50_4 : block 530 525 231 1220 50 64 80 = 225111456 := by decide +kernel
private theorem b_50_5 : block 530 525 231 1220 50 80 96 = 212601226 := by decide +kernel
private theorem b_50_6 : block 530 525 231 1220 50 96 112 = 199699175 := by decide +kernel
private theorem b_50_7 : block 530 525 231 1220 50 112 128 = 182511449 := by decide +kernel
private theorem b_50_8 : block 530 525 231 1220 50 128 144 = 158365984 := by decide +kernel
private theorem b_50_9 : block 530 525 231 1220 50 144 160 = 124816103 := by decide +kernel
private theorem b_50_10 : block 530 525 231 1220 50 160 176 = 79415069 := by decide +kernel
private theorem b_50_11 : block 530 525 231 1220 50 176 182 = 15234854 := by decide +kernel
private theorem row_50 : row 530 525 231 1220 50 = 2236469823 := by
  rw [row_eq_block 530 525 231 1220 50]
  have h0 : block 530 525 231 1220 50 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 50 0 16 = 281940795 := advance (by decide) h0 b_50_0
  have h2 : block 530 525 231 1220 50 0 32 = 548474651 := advance (by decide) h1 b_50_1
  have h3 : block 530 525 231 1220 50 0 48 = 800478928 := advance (by decide) h2 b_50_2
  have h4 : block 530 525 231 1220 50 0 64 = 1038714507 := advance (by decide) h3 b_50_3
  have h5 : block 530 525 231 1220 50 0 80 = 1263825963 := advance (by decide) h4 b_50_4
  have h6 : block 530 525 231 1220 50 0 96 = 1476427189 := advance (by decide) h5 b_50_5
  have h7 : block 530 525 231 1220 50 0 112 = 1676126364 := advance (by decide) h6 b_50_6
  have h8 : block 530 525 231 1220 50 0 128 = 1858637813 := advance (by decide) h7 b_50_7
  have h9 : block 530 525 231 1220 50 0 144 = 2017003797 := advance (by decide) h8 b_50_8
  have h10 : block 530 525 231 1220 50 0 160 = 2141819900 := advance (by decide) h9 b_50_9
  have h11 : block 530 525 231 1220 50 0 176 = 2221234969 := advance (by decide) h10 b_50_10
  have h12 : block 530 525 231 1220 50 0 182 = 2236469823 := advance (by decide) h11 b_50_11
  exact h12
private theorem b_51_0 : block 530 525 231 1220 51 0 16 = 280688423 := by decide +kernel
private theorem b_51_1 : block 530 525 231 1220 51 16 32 = 265419042 := by decide +kernel
private theorem b_51_2 : block 530 525 231 1220 51 32 48 = 250972407 := by decide +kernel
private theorem b_51_3 : block 530 525 231 1220 51 48 64 = 237232039 := by decide +kernel
private theorem b_51_4 : block 530 525 231 1220 51 64 80 = 224081634 := by decide +kernel
private theorem b_51_5 : block 530 525 231 1220 51 80 96 = 211482777 := by decide +kernel
private theorem b_51_6 : block 530 525 231 1220 51 96 112 = 198272359 := by decide +kernel
private theorem b_51_7 : block 530 525 231 1220 51 112 128 = 180523481 := by decide +kernel
private theorem b_51_8 : block 530 525 231 1220 51 128 144 = 155587488 := by decide +kernel
private theorem b_51_9 : block 530 525 231 1220 51 144 160 = 121017703 := by decide +kernel
private theorem b_51_10 : block 530 525 231 1220 51 160 176 = 74367389 := by decide +kernel
private theorem b_51_11 : block 530 525 231 1220 51 176 181 = 11442395 := by decide +kernel
private theorem row_51 : row 530 525 231 1220 51 = 2211087137 := by
  rw [row_eq_block 530 525 231 1220 51]
  have h0 : block 530 525 231 1220 51 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 51 0 16 = 280688423 := advance (by decide) h0 b_51_0
  have h2 : block 530 525 231 1220 51 0 32 = 546107465 := advance (by decide) h1 b_51_1
  have h3 : block 530 525 231 1220 51 0 48 = 797079872 := advance (by decide) h2 b_51_2
  have h4 : block 530 525 231 1220 51 0 64 = 1034311911 := advance (by decide) h3 b_51_3
  have h5 : block 530 525 231 1220 51 0 80 = 1258393545 := advance (by decide) h4 b_51_4
  have h6 : block 530 525 231 1220 51 0 96 = 1469876322 := advance (by decide) h5 b_51_5
  have h7 : block 530 525 231 1220 51 0 112 = 1668148681 := advance (by decide) h6 b_51_6
  have h8 : block 530 525 231 1220 51 0 128 = 1848672162 := advance (by decide) h7 b_51_7
  have h9 : block 530 525 231 1220 51 0 144 = 2004259650 := advance (by decide) h8 b_51_8
  have h10 : block 530 525 231 1220 51 0 160 = 2125277353 := advance (by decide) h9 b_51_9
  have h11 : block 530 525 231 1220 51 0 176 = 2199644742 := advance (by decide) h10 b_51_10
  have h12 : block 530 525 231 1220 51 0 181 = 2211087137 := advance (by decide) h11 b_51_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (50 + r)) 2 = 4447556960 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (50 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (50 + r)) 1 = 2236469823 := advanceRow h0 row_50
  have h2 : sumTo (fun r => row 530 525 231 1220 (50 + r)) 2 = 4447556960 := advanceRow h1 row_51
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank38
