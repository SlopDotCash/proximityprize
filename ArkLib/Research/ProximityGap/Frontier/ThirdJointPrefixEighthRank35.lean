/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 44..45 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank35
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_44_0 : block 530 525 231 1220 44 0 16 = 290260083 := by decide +kernel
private theorem b_44_1 : block 530 525 231 1220 44 16 32 = 273812756 := by decide +kernel
private theorem b_44_2 : block 530 525 231 1220 44 32 48 = 258570473 := by decide +kernel
private theorem b_44_3 : block 530 525 231 1220 44 48 64 = 244416755 := by decide +kernel
private theorem b_44_4 : block 530 525 231 1220 44 64 80 = 231235284 := by decide +kernel
private theorem b_44_5 : block 530 525 231 1220 44 80 96 = 219010381 := by decide +kernel
private theorem b_44_6 : block 530 525 231 1220 44 96 112 = 207520423 := by decide +kernel
private theorem b_44_7 : block 530 525 231 1220 44 112 128 = 193269529 := by decide +kernel
private theorem b_44_8 : block 530 525 231 1220 44 128 144 = 173437152 := by decide +kernel
private theorem b_44_9 : block 530 525 231 1220 44 144 160 = 145576615 := by decide +kernel
private theorem b_44_10 : block 530 525 231 1220 44 160 176 = 107241181 := by decide +kernel
private theorem b_44_11 : block 530 525 231 1220 44 176 188 = 47588722 := by decide +kernel
private theorem row_44 : row 530 525 231 1220 44 = 2391939354 := by
  rw [row_eq_block 530 525 231 1220 44]
  have h0 : block 530 525 231 1220 44 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 44 0 16 = 290260083 := advance (by decide) h0 b_44_0
  have h2 : block 530 525 231 1220 44 0 32 = 564072839 := advance (by decide) h1 b_44_1
  have h3 : block 530 525 231 1220 44 0 48 = 822643312 := advance (by decide) h2 b_44_2
  have h4 : block 530 525 231 1220 44 0 64 = 1067060067 := advance (by decide) h3 b_44_3
  have h5 : block 530 525 231 1220 44 0 80 = 1298295351 := advance (by decide) h4 b_44_4
  have h6 : block 530 525 231 1220 44 0 96 = 1517305732 := advance (by decide) h5 b_44_5
  have h7 : block 530 525 231 1220 44 0 112 = 1724826155 := advance (by decide) h6 b_44_6
  have h8 : block 530 525 231 1220 44 0 128 = 1918095684 := advance (by decide) h7 b_44_7
  have h9 : block 530 525 231 1220 44 0 144 = 2091532836 := advance (by decide) h8 b_44_8
  have h10 : block 530 525 231 1220 44 0 160 = 2237109451 := advance (by decide) h9 b_44_9
  have h11 : block 530 525 231 1220 44 0 176 = 2344350632 := advance (by decide) h10 b_44_10
  have h12 : block 530 525 231 1220 44 0 188 = 2391939354 := advance (by decide) h11 b_44_11
  exact h12
private theorem b_45_0 : block 530 525 231 1220 45 0 16 = 288770975 := by decide +kernel
private theorem b_45_1 : block 530 525 231 1220 45 16 32 = 272522646 := by decide +kernel
private theorem b_45_2 : block 530 525 231 1220 45 32 48 = 257424747 := by decide +kernel
private theorem b_45_3 : block 530 525 231 1220 45 48 64 = 243360799 := by decide +kernel
private theorem b_45_4 : block 530 525 231 1220 45 64 80 = 230214486 := by decide +kernel
private theorem b_45_5 : block 530 525 231 1220 45 80 96 = 217970181 := by decide +kernel
private theorem b_45_6 : block 530 525 231 1220 45 96 112 = 206295975 := by decide +kernel
private theorem b_45_7 : block 530 525 231 1220 45 112 128 = 191606809 := by decide +kernel
private theorem b_45_8 : block 530 525 231 1220 45 128 144 = 171106784 := by decide +kernel
private theorem b_45_9 : block 530 525 231 1220 45 144 160 = 142349223 := by decide +kernel
private theorem b_45_10 : block 530 525 231 1220 45 160 176 = 102887389 := by decide +kernel
private theorem b_45_11 : block 530 525 231 1220 45 176 187 = 41106824 := by decide +kernel
private theorem row_45 : row 530 525 231 1220 45 = 2365616838 := by
  rw [row_eq_block 530 525 231 1220 45]
  have h0 : block 530 525 231 1220 45 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 45 0 16 = 288770975 := advance (by decide) h0 b_45_0
  have h2 : block 530 525 231 1220 45 0 32 = 561293621 := advance (by decide) h1 b_45_1
  have h3 : block 530 525 231 1220 45 0 48 = 818718368 := advance (by decide) h2 b_45_2
  have h4 : block 530 525 231 1220 45 0 64 = 1062079167 := advance (by decide) h3 b_45_3
  have h5 : block 530 525 231 1220 45 0 80 = 1292293653 := advance (by decide) h4 b_45_4
  have h6 : block 530 525 231 1220 45 0 96 = 1510263834 := advance (by decide) h5 b_45_5
  have h7 : block 530 525 231 1220 45 0 112 = 1716559809 := advance (by decide) h6 b_45_6
  have h8 : block 530 525 231 1220 45 0 128 = 1908166618 := advance (by decide) h7 b_45_7
  have h9 : block 530 525 231 1220 45 0 144 = 2079273402 := advance (by decide) h8 b_45_8
  have h10 : block 530 525 231 1220 45 0 160 = 2221622625 := advance (by decide) h9 b_45_9
  have h11 : block 530 525 231 1220 45 0 176 = 2324510014 := advance (by decide) h10 b_45_10
  have h12 : block 530 525 231 1220 45 0 187 = 2365616838 := advance (by decide) h11 b_45_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (44 + r)) 2 = 4757556192 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (44 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (44 + r)) 1 = 2391939354 := advanceRow h0 row_44
  have h2 : sumTo (fun r => row 530 525 231 1220 (44 + r)) 2 = 4757556192 := advanceRow h1 row_45
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank35
