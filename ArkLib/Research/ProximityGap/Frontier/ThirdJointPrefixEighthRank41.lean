/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 57..59 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank41
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_57_0 : block 530 525 231 1220 57 0 16 = 273856943 := by decide +kernel
private theorem b_57_1 : block 530 525 231 1220 57 16 32 = 259197870 := by decide +kernel
private theorem b_57_2 : block 530 525 231 1220 57 32 48 = 245033859 := by decide +kernel
private theorem b_57_3 : block 530 525 231 1220 57 48 64 = 231248431 := by decide +kernel
private theorem b_57_4 : block 530 525 231 1220 57 64 80 = 217725294 := by decide +kernel
private theorem b_57_5 : block 530 525 231 1220 57 80 96 = 204321759 := by decide +kernel
private theorem b_57_6 : block 530 525 231 1220 57 96 112 = 188808743 := by decide +kernel
private theorem b_57_7 : block 530 525 231 1220 57 112 128 = 167262873 := by decide +kernel
private theorem b_57_8 : block 530 525 231 1220 57 128 144 = 137153632 := by decide +kernel
private theorem b_57_9 : block 530 525 231 1220 57 144 160 = 96034343 := by decide +kernel
private theorem b_57_10 : block 530 525 231 1220 57 160 175 = 40754669 := by decide +kernel
private theorem row_57 : row 530 525 231 1220 57 = 2061398416 := by
  rw [row_eq_block 530 525 231 1220 57]
  have h0 : block 530 525 231 1220 57 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 57 0 16 = 273856943 := advance (by decide) h0 b_57_0
  have h2 : block 530 525 231 1220 57 0 32 = 533054813 := advance (by decide) h1 b_57_1
  have h3 : block 530 525 231 1220 57 0 48 = 778088672 := advance (by decide) h2 b_57_2
  have h4 : block 530 525 231 1220 57 0 64 = 1009337103 := advance (by decide) h3 b_57_3
  have h5 : block 530 525 231 1220 57 0 80 = 1227062397 := advance (by decide) h4 b_57_4
  have h6 : block 530 525 231 1220 57 0 96 = 1431384156 := advance (by decide) h5 b_57_5
  have h7 : block 530 525 231 1220 57 0 112 = 1620192899 := advance (by decide) h6 b_57_6
  have h8 : block 530 525 231 1220 57 0 128 = 1787455772 := advance (by decide) h7 b_57_7
  have h9 : block 530 525 231 1220 57 0 144 = 1924609404 := advance (by decide) h8 b_57_8
  have h10 : block 530 525 231 1220 57 0 160 = 2020643747 := advance (by decide) h9 b_57_9
  have h11 : block 530 525 231 1220 57 0 175 = 2061398416 := advance (by decide) h10 b_57_10
  exact h11
private theorem b_58_0 : block 530 525 231 1220 58 0 16 = 272819611 := by decide +kernel
private theorem b_58_1 : block 530 525 231 1220 58 16 32 = 258226416 := by decide +kernel
private theorem b_58_2 : block 530 525 231 1220 58 32 48 = 244073669 := by decide +kernel
private theorem b_58_3 : block 530 525 231 1220 58 48 64 = 230244891 := by decide +kernel
private theorem b_58_4 : block 530 525 231 1220 58 64 80 = 216623792 := by decide +kernel
private theorem b_58_5 : block 530 525 231 1220 58 80 96 = 203037354 := by decide +kernel
private theorem b_58_6 : block 530 525 231 1220 58 96 112 = 187064295 := by decide +kernel
private theorem b_58_7 : block 530 525 231 1220 58 112 128 = 164813913 := by decide +kernel
private theorem b_58_8 : block 530 525 231 1220 58 128 144 = 133770784 := by decide +kernel
private theorem b_58_9 : block 530 525 231 1220 58 144 160 = 91488231 := by decide +kernel
private theorem b_58_10 : block 530 525 231 1220 58 160 174 = 34668295 := by decide +kernel
private theorem row_58 : row 530 525 231 1220 58 = 2036831251 := by
  rw [row_eq_block 530 525 231 1220 58]
  have h0 : block 530 525 231 1220 58 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 58 0 16 = 272819611 := advance (by decide) h0 b_58_0
  have h2 : block 530 525 231 1220 58 0 32 = 531046027 := advance (by decide) h1 b_58_1
  have h3 : block 530 525 231 1220 58 0 48 = 775119696 := advance (by decide) h2 b_58_2
  have h4 : block 530 525 231 1220 58 0 64 = 1005364587 := advance (by decide) h3 b_58_3
  have h5 : block 530 525 231 1220 58 0 80 = 1221988379 := advance (by decide) h4 b_58_4
  have h6 : block 530 525 231 1220 58 0 96 = 1425025733 := advance (by decide) h5 b_58_5
  have h7 : block 530 525 231 1220 58 0 112 = 1612090028 := advance (by decide) h6 b_58_6
  have h8 : block 530 525 231 1220 58 0 128 = 1776903941 := advance (by decide) h7 b_58_7
  have h9 : block 530 525 231 1220 58 0 144 = 1910674725 := advance (by decide) h8 b_58_8
  have h10 : block 530 525 231 1220 58 0 160 = 2002162956 := advance (by decide) h9 b_58_9
  have h11 : block 530 525 231 1220 58 0 174 = 2036831251 := advance (by decide) h10 b_58_10
  exact h11
private theorem b_59_0 : block 530 525 231 1220 59 0 16 = 271807623 := by decide +kernel
private theorem b_59_1 : block 530 525 231 1220 59 16 32 = 257270066 := by decide +kernel
private theorem b_59_2 : block 530 525 231 1220 59 32 48 = 243118343 := by decide +kernel
private theorem b_59_3 : block 530 525 231 1220 59 48 64 = 229235975 := by decide +kernel
private theorem b_59_4 : block 530 525 231 1220 59 64 80 = 215506674 := by decide +kernel
private theorem b_59_5 : block 530 525 231 1220 59 80 96 = 201722341 := by decide +kernel
private theorem b_59_6 : block 530 525 231 1220 59 96 112 = 185267303 := by decide +kernel
private theorem b_59_7 : block 530 525 231 1220 59 112 128 = 162291929 := by decide +kernel
private theorem b_59_8 : block 530 525 231 1220 59 128 144 = 130294432 := by decide +kernel
private theorem b_59_9 : block 530 525 231 1220 59 144 160 = 86828135 := by decide +kernel
private theorem b_59_10 : block 530 525 231 1220 59 160 173 = 29015608 := by decide +kernel
private theorem row_59 : row 530 525 231 1220 59 = 2012358429 := by
  rw [row_eq_block 530 525 231 1220 59]
  have h0 : block 530 525 231 1220 59 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 59 0 16 = 271807623 := advance (by decide) h0 b_59_0
  have h2 : block 530 525 231 1220 59 0 32 = 529077689 := advance (by decide) h1 b_59_1
  have h3 : block 530 525 231 1220 59 0 48 = 772196032 := advance (by decide) h2 b_59_2
  have h4 : block 530 525 231 1220 59 0 64 = 1001432007 := advance (by decide) h3 b_59_3
  have h5 : block 530 525 231 1220 59 0 80 = 1216938681 := advance (by decide) h4 b_59_4
  have h6 : block 530 525 231 1220 59 0 96 = 1418661022 := advance (by decide) h5 b_59_5
  have h7 : block 530 525 231 1220 59 0 112 = 1603928325 := advance (by decide) h6 b_59_6
  have h8 : block 530 525 231 1220 59 0 128 = 1766220254 := advance (by decide) h7 b_59_7
  have h9 : block 530 525 231 1220 59 0 144 = 1896514686 := advance (by decide) h8 b_59_8
  have h10 : block 530 525 231 1220 59 0 160 = 1983342821 := advance (by decide) h9 b_59_9
  have h11 : block 530 525 231 1220 59 0 173 = 2012358429 := advance (by decide) h10 b_59_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (57 + r)) 3 = 6110588096 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (57 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (57 + r)) 1 = 2061398416 := advanceRow h0 row_57
  have h2 : sumTo (fun r => row 530 525 231 1220 (57 + r)) 2 = 4098229667 := advanceRow h1 row_58
  have h3 : sumTo (fun r => row 530 525 231 1220 (57 + r)) 3 = 6110588096 := advanceRow h2 row_59
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank41
