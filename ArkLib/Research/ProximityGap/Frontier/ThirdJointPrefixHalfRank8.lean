/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 25..28 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank8
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_25_0 : block 598 353 152 775 25 0 16 = 348847481 := by decide +kernel
private theorem b_25_1 : block 598 353 152 775 25 16 32 = 325660302 := by decide +kernel
private theorem b_25_2 : block 598 353 152 775 25 32 48 = 300734369 := by decide +kernel
private theorem b_25_3 : block 598 353 152 775 25 48 64 = 274229641 := by decide +kernel
private theorem b_25_4 : block 598 353 152 775 25 64 80 = 246566271 := by decide +kernel
private theorem b_25_5 : block 598 353 152 775 25 80 96 = 211100465 := by decide +kernel
private theorem b_25_6 : block 598 353 152 775 25 96 112 = 163883471 := by decide +kernel
private theorem b_25_7 : block 598 353 152 775 25 112 128 = 102476280 := by decide +kernel
private theorem row_25 : row 598 353 152 775 25 = 1973498280 := by
  rw [row_eq_block 598 353 152 775 25]
  have h0 : block 598 353 152 775 25 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 25 0 16 = 348847481 := advance (by decide) h0 b_25_0
  have h2 : block 598 353 152 775 25 0 32 = 674507783 := advance (by decide) h1 b_25_1
  have h3 : block 598 353 152 775 25 0 48 = 975242152 := advance (by decide) h2 b_25_2
  have h4 : block 598 353 152 775 25 0 64 = 1249471793 := advance (by decide) h3 b_25_3
  have h5 : block 598 353 152 775 25 0 80 = 1496038064 := advance (by decide) h4 b_25_4
  have h6 : block 598 353 152 775 25 0 96 = 1707138529 := advance (by decide) h5 b_25_5
  have h7 : block 598 353 152 775 25 0 112 = 1871022000 := advance (by decide) h6 b_25_6
  have h8 : block 598 353 152 775 25 0 128 = 1973498280 := advance (by decide) h7 b_25_7
  exact h8
private theorem b_26_0 : block 598 353 152 775 26 0 16 = 347693611 := by decide +kernel
private theorem b_26_1 : block 598 353 152 775 26 16 32 = 324159296 := by decide +kernel
private theorem b_26_2 : block 598 353 152 775 26 32 48 = 298833661 := by decide +kernel
private theorem b_26_3 : block 598 353 152 775 26 48 64 = 271878195 := by decide +kernel
private theorem b_26_4 : block 598 353 152 775 26 64 80 = 243534767 := by decide +kernel
private theorem b_26_5 : block 598 353 152 775 26 80 96 = 207044961 := by decide +kernel
private theorem b_26_6 : block 598 353 152 775 26 96 112 = 158576639 := by decide +kernel
private theorem b_26_7 : block 598 353 152 775 26 112 127 = 91859481 := by decide +kernel
private theorem row_26 : row 598 353 152 775 26 = 1943580611 := by
  rw [row_eq_block 598 353 152 775 26]
  have h0 : block 598 353 152 775 26 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 26 0 16 = 347693611 := advance (by decide) h0 b_26_0
  have h2 : block 598 353 152 775 26 0 32 = 671852907 := advance (by decide) h1 b_26_1
  have h3 : block 598 353 152 775 26 0 48 = 970686568 := advance (by decide) h2 b_26_2
  have h4 : block 598 353 152 775 26 0 64 = 1242564763 := advance (by decide) h3 b_26_3
  have h5 : block 598 353 152 775 26 0 80 = 1486099530 := advance (by decide) h4 b_26_4
  have h6 : block 598 353 152 775 26 0 96 = 1693144491 := advance (by decide) h5 b_26_5
  have h7 : block 598 353 152 775 26 0 112 = 1851721130 := advance (by decide) h6 b_26_6
  have h8 : block 598 353 152 775 26 0 127 = 1943580611 := advance (by decide) h7 b_26_7
  exact h8
private theorem b_27_0 : block 598 353 152 775 27 0 16 = 346512813 := by decide +kernel
private theorem b_27_1 : block 598 353 152 775 27 16 32 = 322621378 := by decide +kernel
private theorem b_27_2 : block 598 353 152 775 27 32 48 = 296886057 := by decide +kernel
private theorem b_27_3 : block 598 353 152 775 27 48 64 = 269469564 := by decide +kernel
private theorem b_27_4 : block 598 353 152 775 27 64 80 = 240421359 := by decide +kernel
private theorem b_27_5 : block 598 353 152 775 27 80 96 = 202887329 := by decide +kernel
private theorem b_27_6 : block 598 353 152 775 27 96 112 = 153147455 := by decide +kernel
private theorem b_27_7 : block 598 353 152 775 27 112 126 = 81749465 := by decide +kernel
private theorem row_27 : row 598 353 152 775 27 = 1913695420 := by
  rw [row_eq_block 598 353 152 775 27]
  have h0 : block 598 353 152 775 27 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 27 0 16 = 346512813 := advance (by decide) h0 b_27_0
  have h2 : block 598 353 152 775 27 0 32 = 669134191 := advance (by decide) h1 b_27_1
  have h3 : block 598 353 152 775 27 0 48 = 966020248 := advance (by decide) h2 b_27_2
  have h4 : block 598 353 152 775 27 0 64 = 1235489812 := advance (by decide) h3 b_27_3
  have h5 : block 598 353 152 775 27 0 80 = 1475911171 := advance (by decide) h4 b_27_4
  have h6 : block 598 353 152 775 27 0 96 = 1678798500 := advance (by decide) h5 b_27_5
  have h7 : block 598 353 152 775 27 0 112 = 1831945955 := advance (by decide) h6 b_27_6
  have h8 : block 598 353 152 775 27 0 126 = 1913695420 := advance (by decide) h7 b_27_7
  exact h8
private theorem b_28_0 : block 598 353 152 775 28 0 16 = 345303775 := by decide +kernel
private theorem b_28_1 : block 598 353 152 775 28 16 32 = 321045236 := by decide +kernel
private theorem b_28_2 : block 598 353 152 775 28 32 48 = 294890245 := by decide +kernel
private theorem b_28_3 : block 598 353 152 775 28 48 64 = 267002113 := by decide +kernel
private theorem b_28_4 : block 598 353 152 775 28 64 80 = 237224287 := by decide +kernel
private theorem b_28_5 : block 598 353 152 775 28 80 96 = 198625809 := by decide +kernel
private theorem b_28_6 : block 598 353 152 775 28 96 112 = 147594159 := by decide +kernel
private theorem b_28_7 : block 598 353 152 775 28 112 125 = 72157491 := by decide +kernel
private theorem row_28 : row 598 353 152 775 28 = 1883843115 := by
  rw [row_eq_block 598 353 152 775 28]
  have h0 : block 598 353 152 775 28 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 28 0 16 = 345303775 := advance (by decide) h0 b_28_0
  have h2 : block 598 353 152 775 28 0 32 = 666349011 := advance (by decide) h1 b_28_1
  have h3 : block 598 353 152 775 28 0 48 = 961239256 := advance (by decide) h2 b_28_2
  have h4 : block 598 353 152 775 28 0 64 = 1228241369 := advance (by decide) h3 b_28_3
  have h5 : block 598 353 152 775 28 0 80 = 1465465656 := advance (by decide) h4 b_28_4
  have h6 : block 598 353 152 775 28 0 96 = 1664091465 := advance (by decide) h5 b_28_5
  have h7 : block 598 353 152 775 28 0 112 = 1811685624 := advance (by decide) h6 b_28_6
  have h8 : block 598 353 152 775 28 0 125 = 1883843115 := advance (by decide) h7 b_28_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (25 + r)) 4 = 7714617426 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (25 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (25 + r)) 1 = 1973498280 := advanceRow h0 row_25
  have h2 : sumTo (fun r => row 598 353 152 775 (25 + r)) 2 = 3917078891 := advanceRow h1 row_26
  have h3 : sumTo (fun r => row 598 353 152 775 (25 + r)) 3 = 5830774311 := advanceRow h2 row_27
  have h4 : sumTo (fun r => row 598 353 152 775 (25 + r)) 4 = 7714617426 := advanceRow h3 row_28
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank8
