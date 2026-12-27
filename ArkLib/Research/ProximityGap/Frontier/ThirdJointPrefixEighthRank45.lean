/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 69..72 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank45
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_69_0 : block 530 525 231 1220 69 0 16 = 262785983 := by decide +kernel
private theorem b_69_1 : block 530 525 231 1220 69 16 32 = 248241606 := by decide +kernel
private theorem b_69_2 : block 530 525 231 1220 69 32 48 = 233536923 := by decide +kernel
private theorem b_69_3 : block 530 525 231 1220 69 48 64 = 218555455 := by decide +kernel
private theorem b_69_4 : block 530 525 231 1220 69 64 80 = 203180934 := by decide +kernel
private theorem b_69_5 : block 530 525 231 1220 69 80 96 = 186427680 := by decide +kernel
private theorem b_69_6 : block 530 525 231 1220 69 96 112 = 163926759 := by decide +kernel
private theorem b_69_7 : block 530 525 231 1220 69 112 128 = 132556633 := by decide +kernel
private theorem b_69_8 : block 530 525 231 1220 69 128 144 = 89870624 := by decide +kernel
private theorem b_69_9 : block 530 525 231 1220 69 144 160 = 33422055 := by decide +kernel
private theorem row_69 : row 530 525 231 1220 69 = 1772504652 := by
  rw [row_eq_block 530 525 231 1220 69]
  have h0 : block 530 525 231 1220 69 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 69 0 16 = 262785983 := advance (by decide) h0 b_69_0
  have h2 : block 530 525 231 1220 69 0 32 = 511027589 := advance (by decide) h1 b_69_1
  have h3 : block 530 525 231 1220 69 0 48 = 744564512 := advance (by decide) h2 b_69_2
  have h4 : block 530 525 231 1220 69 0 64 = 963119967 := advance (by decide) h3 b_69_3
  have h5 : block 530 525 231 1220 69 0 80 = 1166300901 := advance (by decide) h4 b_69_4
  have h6 : block 530 525 231 1220 69 0 96 = 1352728581 := advance (by decide) h5 b_69_5
  have h7 : block 530 525 231 1220 69 0 112 = 1516655340 := advance (by decide) h6 b_69_6
  have h8 : block 530 525 231 1220 69 0 128 = 1649211973 := advance (by decide) h7 b_69_7
  have h9 : block 530 525 231 1220 69 0 144 = 1739082597 := advance (by decide) h8 b_69_8
  have h10 : block 530 525 231 1220 69 0 160 = 1772504652 := advance (by decide) h9 b_69_9
  exact h10
private theorem b_70_0 : block 530 525 231 1220 70 0 16 = 261964075 := by decide +kernel
private theorem b_70_1 : block 530 525 231 1220 70 16 32 = 247362696 := by decide +kernel
private theorem b_70_2 : block 530 525 231 1220 70 32 48 = 232546397 := by decide +kernel
private theorem b_70_3 : block 530 525 231 1220 70 48 64 = 217398699 := by decide +kernel
private theorem b_70_4 : block 530 525 231 1220 70 64 80 = 201803336 := by decide +kernel
private theorem b_70_5 : block 530 525 231 1220 70 80 96 = 184630944 := by decide +kernel
private theorem b_70_6 : block 530 525 231 1220 70 96 112 = 161402983 := by decide +kernel
private theorem b_70_7 : block 530 525 231 1220 70 112 128 = 129076441 := by decide +kernel
private theorem b_70_8 : block 530 525 231 1220 70 128 144 = 85204640 := by decide +kernel
private theorem b_70_9 : block 530 525 231 1220 70 144 158 = 27626060 := by decide +kernel
private theorem row_70 : row 530 525 231 1220 70 = 1749016271 := by
  rw [row_eq_block 530 525 231 1220 70]
  have h0 : block 530 525 231 1220 70 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 70 0 16 = 261964075 := advance (by decide) h0 b_70_0
  have h2 : block 530 525 231 1220 70 0 32 = 509326771 := advance (by decide) h1 b_70_1
  have h3 : block 530 525 231 1220 70 0 48 = 741873168 := advance (by decide) h2 b_70_2
  have h4 : block 530 525 231 1220 70 0 64 = 959271867 := advance (by decide) h3 b_70_3
  have h5 : block 530 525 231 1220 70 0 80 = 1161075203 := advance (by decide) h4 b_70_4
  have h6 : block 530 525 231 1220 70 0 96 = 1345706147 := advance (by decide) h5 b_70_5
  have h7 : block 530 525 231 1220 70 0 112 = 1507109130 := advance (by decide) h6 b_70_6
  have h8 : block 530 525 231 1220 70 0 128 = 1636185571 := advance (by decide) h7 b_70_7
  have h9 : block 530 525 231 1220 70 0 144 = 1721390211 := advance (by decide) h8 b_70_8
  have h10 : block 530 525 231 1220 70 0 158 = 1749016271 := advance (by decide) h9 b_70_9
  exact h10
private theorem b_71_0 : block 530 525 231 1220 71 0 16 = 261151383 := by decide +kernel
private theorem b_71_1 : block 530 525 231 1220 71 16 32 = 246482762 := by decide +kernel
private theorem b_71_2 : block 530 525 231 1220 71 32 48 = 231544607 := by decide +kernel
private theorem b_71_3 : block 530 525 231 1220 71 48 64 = 216220439 := by decide +kernel
private theorem b_71_4 : block 530 525 231 1220 71 64 80 = 200393333 := by decide +kernel
private theorem b_71_5 : block 530 525 231 1220 71 80 96 = 182771744 := by decide +kernel
private theorem b_71_6 : block 530 525 231 1220 71 96 112 = 158794215 := by decide +kernel
private theorem b_71_7 : block 530 525 231 1220 71 112 128 = 125488729 := by decide +kernel
private theorem b_71_8 : block 530 525 231 1220 71 128 144 = 80408608 := by decide +kernel
private theorem b_71_9 : block 530 525 231 1220 71 144 157 = 22400323 := by decide +kernel
private theorem row_71 : row 530 525 231 1220 71 = 1725656143 := by
  rw [row_eq_block 530 525 231 1220 71]
  have h0 : block 530 525 231 1220 71 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 71 0 16 = 261151383 := advance (by decide) h0 b_71_0
  have h2 : block 530 525 231 1220 71 0 32 = 507634145 := advance (by decide) h1 b_71_1
  have h3 : block 530 525 231 1220 71 0 48 = 739178752 := advance (by decide) h2 b_71_2
  have h4 : block 530 525 231 1220 71 0 64 = 955399191 := advance (by decide) h3 b_71_3
  have h5 : block 530 525 231 1220 71 0 80 = 1155792524 := advance (by decide) h4 b_71_4
  have h6 : block 530 525 231 1220 71 0 96 = 1338564268 := advance (by decide) h5 b_71_5
  have h7 : block 530 525 231 1220 71 0 112 = 1497358483 := advance (by decide) h6 b_71_6
  have h8 : block 530 525 231 1220 71 0 128 = 1622847212 := advance (by decide) h7 b_71_7
  have h9 : block 530 525 231 1220 71 0 144 = 1703255820 := advance (by decide) h8 b_71_8
  have h10 : block 530 525 231 1220 71 0 157 = 1725656143 := advance (by decide) h9 b_71_9
  exact h10
private theorem b_72_0 : block 530 525 231 1220 72 0 16 = 260346563 := by decide +kernel
private theorem b_72_1 : block 530 525 231 1220 72 16 32 = 245600460 := by decide +kernel
private theorem b_72_2 : block 530 525 231 1220 72 32 48 = 230530209 := by decide +kernel
private theorem b_72_3 : block 530 525 231 1220 72 48 64 = 215019331 := by decide +kernel
private theorem b_72_4 : block 530 525 231 1220 72 64 80 = 198949543 := by decide +kernel
private theorem b_72_5 : block 530 525 231 1220 72 80 96 = 180856160 := by decide +kernel
private theorem b_72_6 : block 530 525 231 1220 72 96 112 = 156108583 := by decide +kernel
private theorem b_72_7 : block 530 525 231 1220 72 112 128 = 121803673 := by decide +kernel
private theorem b_72_8 : block 530 525 231 1220 72 128 144 = 75494752 := by decide +kernel
private theorem b_72_9 : block 530 525 231 1220 72 144 155 = 17629832 := by decide +kernel
private theorem row_72 : row 530 525 231 1220 72 = 1702339106 := by
  rw [row_eq_block 530 525 231 1220 72]
  have h0 : block 530 525 231 1220 72 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 72 0 16 = 260346563 := advance (by decide) h0 b_72_0
  have h2 : block 530 525 231 1220 72 0 32 = 505947023 := advance (by decide) h1 b_72_1
  have h3 : block 530 525 231 1220 72 0 48 = 736477232 := advance (by decide) h2 b_72_2
  have h4 : block 530 525 231 1220 72 0 64 = 951496563 := advance (by decide) h3 b_72_3
  have h5 : block 530 525 231 1220 72 0 80 = 1150446106 := advance (by decide) h4 b_72_4
  have h6 : block 530 525 231 1220 72 0 96 = 1331302266 := advance (by decide) h5 b_72_5
  have h7 : block 530 525 231 1220 72 0 112 = 1487410849 := advance (by decide) h6 b_72_6
  have h8 : block 530 525 231 1220 72 0 128 = 1609214522 := advance (by decide) h7 b_72_7
  have h9 : block 530 525 231 1220 72 0 144 = 1684709274 := advance (by decide) h8 b_72_8
  have h10 : block 530 525 231 1220 72 0 155 = 1702339106 := advance (by decide) h9 b_72_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (69 + r)) 4 = 6949516172 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (69 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (69 + r)) 1 = 1772504652 := advanceRow h0 row_69
  have h2 : sumTo (fun r => row 530 525 231 1220 (69 + r)) 2 = 3521520923 := advanceRow h1 row_70
  have h3 : sumTo (fun r => row 530 525 231 1220 (69 + r)) 3 = 5247177066 := advanceRow h2 row_71
  have h4 : sumTo (fun r => row 530 525 231 1220 (69 + r)) 4 = 6949516172 := advanceRow h3 row_72
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank45
