/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 49..52 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank23
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_49_0 : block 541 437 194 943 49 0 16 = 270026112 := by decide +kernel
private theorem b_49_1 : block 541 437 194 943 49 16 32 = 253596757 := by decide +kernel
private theorem b_49_2 : block 541 437 194 943 49 32 48 = 236377235 := by decide +kernel
private theorem b_49_3 : block 541 437 194 943 49 48 64 = 218251328 := by decide +kernel
private theorem b_49_4 : block 541 437 194 943 49 64 80 = 199022129 := by decide +kernel
private theorem b_49_5 : block 541 437 194 943 49 80 96 = 175764529 := by decide +kernel
private theorem b_49_6 : block 541 437 194 943 49 96 112 = 143736056 := by decide +kernel
private theorem b_49_7 : block 541 437 194 943 49 112 128 = 100337087 := by decide +kernel
private theorem b_49_8 : block 541 437 194 943 49 128 144 = 43120945 := by decide +kernel
private theorem b_49_9 : block 541 437 194 943 49 144 146 = 583748 := by decide +kernel
private theorem row_49 : row 541 437 194 943 49 = 1640815926 := by
  rw [row_eq_block 541 437 194 943 49]
  have h0 : block 541 437 194 943 49 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 49 0 16 = 270026112 := advance (by decide) h0 b_49_0
  have h2 : block 541 437 194 943 49 0 32 = 523622869 := advance (by decide) h1 b_49_1
  have h3 : block 541 437 194 943 49 0 48 = 760000104 := advance (by decide) h2 b_49_2
  have h4 : block 541 437 194 943 49 0 64 = 978251432 := advance (by decide) h3 b_49_3
  have h5 : block 541 437 194 943 49 0 80 = 1177273561 := advance (by decide) h4 b_49_4
  have h6 : block 541 437 194 943 49 0 96 = 1353038090 := advance (by decide) h5 b_49_5
  have h7 : block 541 437 194 943 49 0 112 = 1496774146 := advance (by decide) h6 b_49_6
  have h8 : block 541 437 194 943 49 0 128 = 1597111233 := advance (by decide) h7 b_49_7
  have h9 : block 541 437 194 943 49 0 144 = 1640232178 := advance (by decide) h8 b_49_8
  have h10 : block 541 437 194 943 49 0 146 = 1640815926 := advance (by decide) h9 b_49_9
  exact h10
private theorem b_50_0 : block 541 437 194 943 50 0 16 = 269198530 := by decide +kernel
private theorem b_50_1 : block 541 437 194 943 50 16 32 = 252594071 := by decide +kernel
private theorem b_50_2 : block 541 437 194 943 50 32 48 = 235144831 := by decide +kernel
private theorem b_50_3 : block 541 437 194 943 50 48 64 = 216734594 := by decide +kernel
private theorem b_50_4 : block 541 437 194 943 50 64 80 = 197137141 := by decide +kernel
private theorem b_50_5 : block 541 437 194 943 50 80 96 = 173181377 := by decide +kernel
private theorem b_50_6 : block 541 437 194 943 50 96 112 = 140191368 := by decide +kernel
private theorem b_50_7 : block 541 437 194 943 50 112 128 = 95601487 := by decide +kernel
private theorem b_50_8 : block 541 437 194 943 50 128 144 = 36965057 := by decide +kernel
private theorem row_50 : row 541 437 194 943 50 = 1616748456 := by
  rw [row_eq_block 541 437 194 943 50]
  have h0 : block 541 437 194 943 50 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 50 0 16 = 269198530 := advance (by decide) h0 b_50_0
  have h2 : block 541 437 194 943 50 0 32 = 521792601 := advance (by decide) h1 b_50_1
  have h3 : block 541 437 194 943 50 0 48 = 756937432 := advance (by decide) h2 b_50_2
  have h4 : block 541 437 194 943 50 0 64 = 973672026 := advance (by decide) h3 b_50_3
  have h5 : block 541 437 194 943 50 0 80 = 1170809167 := advance (by decide) h4 b_50_4
  have h6 : block 541 437 194 943 50 0 96 = 1343990544 := advance (by decide) h5 b_50_5
  have h7 : block 541 437 194 943 50 0 112 = 1484181912 := advance (by decide) h6 b_50_6
  have h8 : block 541 437 194 943 50 0 128 = 1579783399 := advance (by decide) h7 b_50_7
  have h9 : block 541 437 194 943 50 0 144 = 1616748456 := advance (by decide) h8 b_50_8
  exact h9
private theorem b_51_0 : block 541 437 194 943 51 0 16 = 268364980 := by decide +kernel
private theorem b_51_1 : block 541 437 194 943 51 16 32 = 251575177 := by decide +kernel
private theorem b_51_2 : block 541 437 194 943 51 32 48 = 233885979 := by decide +kernel
private theorem b_51_3 : block 541 437 194 943 51 48 64 = 215181172 := by decide +kernel
private theorem b_51_4 : block 541 437 194 943 51 64 80 = 195195907 := by decide +kernel
private theorem b_51_5 : block 541 437 194 943 51 80 96 = 170512705 := by decide +kernel
private theorem b_51_6 : block 541 437 194 943 51 96 112 = 136538632 := by decide +kernel
private theorem b_51_7 : block 541 437 194 943 51 112 128 = 90735311 := by decide +kernel
private theorem b_51_8 : block 541 437 194 943 51 128 143 = 30804305 := by decide +kernel
private theorem row_51 : row 541 437 194 943 51 = 1592794168 := by
  rw [row_eq_block 541 437 194 943 51]
  have h0 : block 541 437 194 943 51 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 51 0 16 = 268364980 := advance (by decide) h0 b_51_0
  have h2 : block 541 437 194 943 51 0 32 = 519940157 := advance (by decide) h1 b_51_1
  have h3 : block 541 437 194 943 51 0 48 = 753826136 := advance (by decide) h2 b_51_2
  have h4 : block 541 437 194 943 51 0 64 = 969007308 := advance (by decide) h3 b_51_3
  have h5 : block 541 437 194 943 51 0 80 = 1164203215 := advance (by decide) h4 b_51_4
  have h6 : block 541 437 194 943 51 0 96 = 1334715920 := advance (by decide) h5 b_51_5
  have h7 : block 541 437 194 943 51 0 112 = 1471254552 := advance (by decide) h6 b_51_6
  have h8 : block 541 437 194 943 51 0 128 = 1561989863 := advance (by decide) h7 b_51_7
  have h9 : block 541 437 194 943 51 0 143 = 1592794168 := advance (by decide) h8 b_51_8
  exact h9
private theorem b_52_0 : block 541 437 194 943 52 0 16 = 267524118 := by decide +kernel
private theorem b_52_1 : block 541 437 194 943 52 16 32 = 250538731 := by decide +kernel
private theorem b_52_2 : block 541 437 194 943 52 32 48 = 232599335 := by decide +kernel
private theorem b_52_3 : block 541 437 194 943 52 48 64 = 213589718 := by decide +kernel
private theorem b_52_4 : block 541 437 194 943 52 64 80 = 193200587 := by decide +kernel
private theorem b_52_5 : block 541 437 194 943 52 80 96 = 167766737 := by decide +kernel
private theorem b_52_6 : block 541 437 194 943 52 96 112 = 132788120 := by decide +kernel
private theorem b_52_7 : block 541 437 194 943 52 112 128 = 85750879 := by decide +kernel
private theorem b_52_8 : block 541 437 194 943 52 128 141 = 25103796 := by decide +kernel
private theorem row_52 : row 541 437 194 943 52 = 1568862021 := by
  rw [row_eq_block 541 437 194 943 52]
  have h0 : block 541 437 194 943 52 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 52 0 16 = 267524118 := advance (by decide) h0 b_52_0
  have h2 : block 541 437 194 943 52 0 32 = 518062849 := advance (by decide) h1 b_52_1
  have h3 : block 541 437 194 943 52 0 48 = 750662184 := advance (by decide) h2 b_52_2
  have h4 : block 541 437 194 943 52 0 64 = 964251902 := advance (by decide) h3 b_52_3
  have h5 : block 541 437 194 943 52 0 80 = 1157452489 := advance (by decide) h4 b_52_4
  have h6 : block 541 437 194 943 52 0 96 = 1325219226 := advance (by decide) h5 b_52_5
  have h7 : block 541 437 194 943 52 0 112 = 1458007346 := advance (by decide) h6 b_52_6
  have h8 : block 541 437 194 943 52 0 128 = 1543758225 := advance (by decide) h7 b_52_7
  have h9 : block 541 437 194 943 52 0 141 = 1568862021 := advance (by decide) h8 b_52_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (49 + r)) 4 = 6419220571 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (49 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (49 + r)) 1 = 1640815926 := advanceRow h0 row_49
  have h2 : sumTo (fun r => row 541 437 194 943 (49 + r)) 2 = 3257564382 := advanceRow h1 row_50
  have h3 : sumTo (fun r => row 541 437 194 943 (49 + r)) 3 = 4850358550 := advanceRow h2 row_51
  have h4 : sumTo (fun r => row 541 437 194 943 (49 + r)) 4 = 6419220571 := advanceRow h3 row_52
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank23
