/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 21..24 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank7
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_21_0 : block 598 353 152 775 21 0 16 = 353219921 := by decide +kernel
private theorem b_21_1 : block 598 353 152 775 21 16 32 = 331321446 := by decide +kernel
private theorem b_21_2 : block 598 353 152 775 21 32 48 = 307894481 := by decide +kernel
private theorem b_21_3 : block 598 353 152 775 21 48 64 = 283092865 := by decide +kernel
private theorem b_21_4 : block 598 353 152 775 21 64 80 = 257911227 := by decide +kernel
private theorem b_21_5 : block 598 353 152 775 21 80 96 = 226336401 := by decide +kernel
private theorem b_21_6 : block 598 353 152 775 21 96 112 = 183922479 := by decide +kernel
private theorem b_21_7 : block 598 353 152 775 21 112 128 = 128227672 := by decide +kernel
private theorem b_21_8 : block 598 353 152 775 21 128 132 = 21563707 := by decide +kernel
private theorem row_21 : row 598 353 152 775 21 = 2093490199 := by
  rw [row_eq_block 598 353 152 775 21]
  have h0 : block 598 353 152 775 21 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 21 0 16 = 353219921 := advance (by decide) h0 b_21_0
  have h2 : block 598 353 152 775 21 0 32 = 684541367 := advance (by decide) h1 b_21_1
  have h3 : block 598 353 152 775 21 0 48 = 992435848 := advance (by decide) h2 b_21_2
  have h4 : block 598 353 152 775 21 0 64 = 1275528713 := advance (by decide) h3 b_21_3
  have h5 : block 598 353 152 775 21 0 80 = 1533439940 := advance (by decide) h4 b_21_4
  have h6 : block 598 353 152 775 21 0 96 = 1759776341 := advance (by decide) h5 b_21_5
  have h7 : block 598 353 152 775 21 0 112 = 1943698820 := advance (by decide) h6 b_21_6
  have h8 : block 598 353 152 775 21 0 128 = 2071926492 := advance (by decide) h7 b_21_7
  have h9 : block 598 353 152 775 21 0 132 = 2093490199 := advance (by decide) h8 b_21_8
  exact h9
private theorem b_22_0 : block 598 353 152 775 22 0 16 = 352160643 := by decide +kernel
private theorem b_22_1 : block 598 353 152 775 22 16 32 = 329954968 := by decide +kernel
private theorem b_22_2 : block 598 353 152 775 22 32 48 = 306168237 := by decide +kernel
private theorem b_22_3 : block 598 353 152 775 22 48 64 = 280955819 := by decide +kernel
private theorem b_22_4 : block 598 353 152 775 22 64 80 = 255188089 := by decide +kernel
private theorem b_22_5 : block 598 353 152 775 22 80 96 = 222671809 := by decide +kernel
private theorem b_22_6 : block 598 353 152 775 22 96 112 = 179087455 := by decide +kernel
private theorem b_22_7 : block 598 353 152 775 22 112 128 = 121994888 := by decide +kernel
private theorem b_22_8 : block 598 353 152 775 22 128 131 = 15262148 := by decide +kernel
private theorem row_22 : row 598 353 152 775 22 = 2063444056 := by
  rw [row_eq_block 598 353 152 775 22]
  have h0 : block 598 353 152 775 22 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 22 0 16 = 352160643 := advance (by decide) h0 b_22_0
  have h2 : block 598 353 152 775 22 0 32 = 682115611 := advance (by decide) h1 b_22_1
  have h3 : block 598 353 152 775 22 0 48 = 988283848 := advance (by decide) h2 b_22_2
  have h4 : block 598 353 152 775 22 0 64 = 1269239667 := advance (by decide) h3 b_22_3
  have h5 : block 598 353 152 775 22 0 80 = 1524427756 := advance (by decide) h4 b_22_4
  have h6 : block 598 353 152 775 22 0 96 = 1747099565 := advance (by decide) h5 b_22_5
  have h7 : block 598 353 152 775 22 0 112 = 1926187020 := advance (by decide) h6 b_22_6
  have h8 : block 598 353 152 775 22 0 128 = 2048181908 := advance (by decide) h7 b_22_7
  have h9 : block 598 353 152 775 22 0 131 = 2063444056 := advance (by decide) h8 b_22_8
  exact h9
private theorem b_23_0 : block 598 353 152 775 23 0 16 = 351079685 := by decide +kernel
private theorem b_23_1 : block 598 353 152 775 23 16 32 = 328556826 := by decide +kernel
private theorem b_23_2 : block 598 353 152 775 23 32 48 = 304400345 := by decide +kernel
private theorem b_23_3 : block 598 353 152 775 23 48 64 = 278767141 := by decide +kernel
private theorem b_23_4 : block 598 353 152 775 23 64 80 = 252390894 := by decide +kernel
private theorem b_23_5 : block 598 353 152 775 23 80 96 = 218912129 := by decide +kernel
private theorem b_23_6 : block 598 353 152 775 23 96 112 = 174137119 := by decide +kernel
private theorem b_23_7 : block 598 353 152 775 23 112 128 = 115626568 := by decide +kernel
private theorem b_23_8 : block 598 353 152 775 23 128 130 = 9559373 := by decide +kernel
private theorem row_23 : row 598 353 152 775 23 = 2033430080 := by
  rw [row_eq_block 598 353 152 775 23]
  have h0 : block 598 353 152 775 23 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 23 0 16 = 351079685 := advance (by decide) h0 b_23_0
  have h2 : block 598 353 152 775 23 0 32 = 679636511 := advance (by decide) h1 b_23_1
  have h3 : block 598 353 152 775 23 0 48 = 984036856 := advance (by decide) h2 b_23_2
  have h4 : block 598 353 152 775 23 0 64 = 1262803997 := advance (by decide) h3 b_23_3
  have h5 : block 598 353 152 775 23 0 80 = 1515194891 := advance (by decide) h4 b_23_4
  have h6 : block 598 353 152 775 23 0 96 = 1734107020 := advance (by decide) h5 b_23_5
  have h7 : block 598 353 152 775 23 0 112 = 1908244139 := advance (by decide) h6 b_23_6
  have h8 : block 598 353 152 775 23 0 128 = 2023870707 := advance (by decide) h7 b_23_7
  have h9 : block 598 353 152 775 23 0 130 = 2033430080 := advance (by decide) h8 b_23_8
  exact h9
private theorem b_24_0 : block 598 353 152 775 24 0 16 = 349975735 := by decide +kernel
private theorem b_24_1 : block 598 353 152 775 24 16 32 = 327125708 := by decide +kernel
private theorem b_24_2 : block 598 353 152 775 24 32 48 = 302589493 := by decide +kernel
private theorem b_24_3 : block 598 353 152 775 24 48 64 = 276525519 := by decide +kernel
private theorem b_24_4 : block 598 353 152 775 24 64 80 = 249517631 := by decide +kernel
private theorem b_24_5 : block 598 353 152 775 24 80 96 = 215055601 := by decide +kernel
private theorem b_24_6 : block 598 353 152 775 24 96 112 = 169069711 := by decide +kernel
private theorem b_24_7 : block 598 353 152 775 24 112 128 = 109120952 := by decide +kernel
private theorem b_24_8 : block 598 353 152 775 24 128 129 = 4467801 := by decide +kernel
private theorem row_24 : row 598 353 152 775 24 = 2003448151 := by
  rw [row_eq_block 598 353 152 775 24]
  have h0 : block 598 353 152 775 24 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 24 0 16 = 349975735 := advance (by decide) h0 b_24_0
  have h2 : block 598 353 152 775 24 0 32 = 677101443 := advance (by decide) h1 b_24_1
  have h3 : block 598 353 152 775 24 0 48 = 979690936 := advance (by decide) h2 b_24_2
  have h4 : block 598 353 152 775 24 0 64 = 1256216455 := advance (by decide) h3 b_24_3
  have h5 : block 598 353 152 775 24 0 80 = 1505734086 := advance (by decide) h4 b_24_4
  have h6 : block 598 353 152 775 24 0 96 = 1720789687 := advance (by decide) h5 b_24_5
  have h7 : block 598 353 152 775 24 0 112 = 1889859398 := advance (by decide) h6 b_24_6
  have h8 : block 598 353 152 775 24 0 128 = 1998980350 := advance (by decide) h7 b_24_7
  have h9 : block 598 353 152 775 24 0 129 = 2003448151 := advance (by decide) h8 b_24_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (21 + r)) 4 = 8193812486 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (21 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (21 + r)) 1 = 2093490199 := advanceRow h0 row_21
  have h2 : sumTo (fun r => row 598 353 152 775 (21 + r)) 2 = 4156934255 := advanceRow h1 row_22
  have h3 : sumTo (fun r => row 598 353 152 775 (21 + r)) 3 = 6190364335 := advanceRow h2 row_23
  have h4 : sumTo (fun r => row 598 353 152 775 (21 + r)) 4 = 8193812486 := advanceRow h3 row_24
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank7
