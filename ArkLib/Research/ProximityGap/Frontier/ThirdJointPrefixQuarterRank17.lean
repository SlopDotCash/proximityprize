/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 30..32 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank17
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_30_0 : block 541 437 194 943 30 0 16 = 286403770 := by decide +kernel
private theorem b_30_1 : block 541 437 194 943 30 16 32 = 271355791 := by decide +kernel
private theorem b_30_2 : block 541 437 194 943 30 32 48 = 256555311 := by decide +kernel
private theorem b_30_3 : block 541 437 194 943 30 48 64 = 241886074 := by decide +kernel
private theorem b_30_4 : block 541 437 194 943 30 64 80 = 227262901 := by decide +kernel
private theorem b_30_5 : block 541 437 194 943 30 80 96 = 212934107 := by decide +kernel
private theorem b_30_6 : block 541 437 194 943 30 96 112 = 195280168 := by decide +kernel
private theorem b_30_7 : block 541 437 194 943 30 112 128 = 170617327 := by decide +kernel
private theorem b_30_8 : block 541 437 194 943 30 128 144 = 136495457 := by decide +kernel
private theorem b_30_9 : block 541 437 194 943 30 144 160 = 90466840 := by decide +kernel
private theorem b_30_10 : block 541 437 194 943 30 160 165 = 16627070 := by decide +kernel
private theorem row_30 : row 541 437 194 943 30 = 2105884816 := by
  rw [row_eq_block 541 437 194 943 30]
  have h0 : block 541 437 194 943 30 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 30 0 16 = 286403770 := advance (by decide) h0 b_30_0
  have h2 : block 541 437 194 943 30 0 32 = 557759561 := advance (by decide) h1 b_30_1
  have h3 : block 541 437 194 943 30 0 48 = 814314872 := advance (by decide) h2 b_30_2
  have h4 : block 541 437 194 943 30 0 64 = 1056200946 := advance (by decide) h3 b_30_3
  have h5 : block 541 437 194 943 30 0 80 = 1283463847 := advance (by decide) h4 b_30_4
  have h6 : block 541 437 194 943 30 0 96 = 1496397954 := advance (by decide) h5 b_30_5
  have h7 : block 541 437 194 943 30 0 112 = 1691678122 := advance (by decide) h6 b_30_6
  have h8 : block 541 437 194 943 30 0 128 = 1862295449 := advance (by decide) h7 b_30_7
  have h9 : block 541 437 194 943 30 0 144 = 1998790906 := advance (by decide) h8 b_30_8
  have h10 : block 541 437 194 943 30 0 160 = 2089257746 := advance (by decide) h9 b_30_9
  have h11 : block 541 437 194 943 30 0 165 = 2105884816 := advance (by decide) h10 b_30_10
  exact h11
private theorem b_31_0 : block 541 437 194 943 31 0 16 = 285434220 := by decide +kernel
private theorem b_31_1 : block 541 437 194 943 31 16 32 = 270405697 := by decide +kernel
private theorem b_31_2 : block 541 437 194 943 31 32 48 = 255570059 := by decide +kernel
private theorem b_31_3 : block 541 437 194 943 31 48 64 = 240811052 := by decide +kernel
private theorem b_31_4 : block 541 437 194 943 31 64 80 = 226043795 := by decide +kernel
private theorem b_31_5 : block 541 437 194 943 31 80 96 = 211438507 := by decide +kernel
private theorem b_31_6 : block 541 437 194 943 31 96 112 = 193213832 := by decide +kernel
private theorem b_31_7 : block 541 437 194 943 31 112 128 = 167749199 := by decide +kernel
private theorem b_31_8 : block 541 437 194 943 31 128 144 = 132596161 := by decide +kernel
private theorem b_31_9 : block 541 437 194 943 31 144 160 = 85307000 := by decide +kernel
private theorem b_31_10 : block 541 437 194 943 31 160 164 = 12281370 := by decide +kernel
private theorem row_31 : row 541 437 194 943 31 = 2080850892 := by
  rw [row_eq_block 541 437 194 943 31]
  have h0 : block 541 437 194 943 31 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 31 0 16 = 285434220 := advance (by decide) h0 b_31_0
  have h2 : block 541 437 194 943 31 0 32 = 555839917 := advance (by decide) h1 b_31_1
  have h3 : block 541 437 194 943 31 0 48 = 811409976 := advance (by decide) h2 b_31_2
  have h4 : block 541 437 194 943 31 0 64 = 1052221028 := advance (by decide) h3 b_31_3
  have h5 : block 541 437 194 943 31 0 80 = 1278264823 := advance (by decide) h4 b_31_4
  have h6 : block 541 437 194 943 31 0 96 = 1489703330 := advance (by decide) h5 b_31_5
  have h7 : block 541 437 194 943 31 0 112 = 1682917162 := advance (by decide) h6 b_31_6
  have h8 : block 541 437 194 943 31 0 128 = 1850666361 := advance (by decide) h7 b_31_7
  have h9 : block 541 437 194 943 31 0 144 = 1983262522 := advance (by decide) h8 b_31_8
  have h10 : block 541 437 194 943 31 0 160 = 2068569522 := advance (by decide) h9 b_31_9
  have h11 : block 541 437 194 943 31 0 164 = 2080850892 := advance (by decide) h10 b_31_10
  exact h11
private theorem b_32_0 : block 541 437 194 943 32 0 16 = 284484238 := by decide +kernel
private theorem b_32_1 : block 541 437 194 943 32 16 32 = 269464931 := by decide +kernel
private theorem b_32_2 : block 541 437 194 943 32 32 48 = 254583895 := by decide +kernel
private theorem b_32_3 : block 541 437 194 943 32 48 64 = 239724878 := by decide +kernel
private theorem b_32_4 : block 541 437 194 943 32 64 80 = 224803297 := by decide +kernel
private theorem b_32_5 : block 541 437 194 943 32 80 96 = 209902343 := by decide +kernel
private theorem b_32_6 : block 541 437 194 943 32 96 112 = 191085816 := by decide +kernel
private theorem b_32_7 : block 541 437 194 943 32 112 128 = 164798911 := by decide +kernel
private theorem b_32_8 : block 541 437 194 943 32 128 144 = 128594225 := by decide +kernel
private theorem b_32_9 : block 541 437 194 943 32 144 160 = 80024040 := by decide +kernel
private theorem b_32_10 : block 541 437 194 943 32 160 163 = 8434374 := by decide +kernel
private theorem row_32 : row 541 437 194 943 32 = 2055900948 := by
  rw [row_eq_block 541 437 194 943 32]
  have h0 : block 541 437 194 943 32 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 32 0 16 = 284484238 := advance (by decide) h0 b_32_0
  have h2 : block 541 437 194 943 32 0 32 = 553949169 := advance (by decide) h1 b_32_1
  have h3 : block 541 437 194 943 32 0 48 = 808533064 := advance (by decide) h2 b_32_2
  have h4 : block 541 437 194 943 32 0 64 = 1048257942 := advance (by decide) h3 b_32_3
  have h5 : block 541 437 194 943 32 0 80 = 1273061239 := advance (by decide) h4 b_32_4
  have h6 : block 541 437 194 943 32 0 96 = 1482963582 := advance (by decide) h5 b_32_5
  have h7 : block 541 437 194 943 32 0 112 = 1674049398 := advance (by decide) h6 b_32_6
  have h8 : block 541 437 194 943 32 0 128 = 1838848309 := advance (by decide) h7 b_32_7
  have h9 : block 541 437 194 943 32 0 144 = 1967442534 := advance (by decide) h8 b_32_8
  have h10 : block 541 437 194 943 32 0 160 = 2047466574 := advance (by decide) h9 b_32_9
  have h11 : block 541 437 194 943 32 0 163 = 2055900948 := advance (by decide) h10 b_32_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (30 + r)) 3 = 6242636656 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (30 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (30 + r)) 1 = 2105884816 := advanceRow h0 row_30
  have h2 : sumTo (fun r => row 541 437 194 943 (30 + r)) 2 = 4186735708 := advanceRow h1 row_31
  have h3 : sumTo (fun r => row 541 437 194 943 (30 + r)) 3 = 6242636656 := advanceRow h2 row_32
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank17
