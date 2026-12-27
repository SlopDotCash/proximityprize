/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 2..4 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank1
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_2_0 : block 598 353 152 775 2 0 16 = 370971963 := by decide +kernel
private theorem b_2_1 : block 598 353 152 775 2 16 32 = 353013328 := by decide +kernel
private theorem b_2_2 : block 598 353 152 775 2 32 48 = 334524957 := by decide +kernel
private theorem b_2_3 : block 598 353 152 775 2 48 64 = 315631619 := by decide +kernel
private theorem b_2_4 : block 598 353 152 775 2 64 80 = 298122979 := by decide +kernel
private theorem b_2_5 : block 598 353 152 775 2 80 96 = 280237729 := by decide +kernel
private theorem b_2_6 : block 598 353 152 775 2 96 112 = 256219455 := by decide +kernel
private theorem b_2_7 : block 598 353 152 775 2 112 128 = 223239528 := by decide +kernel
private theorem b_2_8 : block 598 353 152 775 2 128 144 = 178832680 := by decide +kernel
private theorem b_2_9 : block 598 353 152 775 2 144 151 = 60811629 := by decide +kernel
private theorem row_2 : row 598 353 152 775 2 = 2671605867 := by
  rw [row_eq_block 598 353 152 775 2]
  have h0 : block 598 353 152 775 2 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 2 0 16 = 370971963 := advance (by decide) h0 b_2_0
  have h2 : block 598 353 152 775 2 0 32 = 723985291 := advance (by decide) h1 b_2_1
  have h3 : block 598 353 152 775 2 0 48 = 1058510248 := advance (by decide) h2 b_2_2
  have h4 : block 598 353 152 775 2 0 64 = 1374141867 := advance (by decide) h3 b_2_3
  have h5 : block 598 353 152 775 2 0 80 = 1672264846 := advance (by decide) h4 b_2_4
  have h6 : block 598 353 152 775 2 0 96 = 1952502575 := advance (by decide) h5 b_2_5
  have h7 : block 598 353 152 775 2 0 112 = 2208722030 := advance (by decide) h6 b_2_6
  have h8 : block 598 353 152 775 2 0 128 = 2431961558 := advance (by decide) h7 b_2_7
  have h9 : block 598 353 152 775 2 0 144 = 2610794238 := advance (by decide) h8 b_2_8
  have h10 : block 598 353 152 775 2 0 151 = 2671605867 := advance (by decide) h9 b_2_9
  exact h10
private theorem b_3_0 : block 598 353 152 775 3 0 16 = 370075325 := by decide +kernel
private theorem b_3_1 : block 598 353 152 775 3 16 32 = 351999186 := by decide +kernel
private theorem b_3_2 : block 598 353 152 775 3 32 48 = 333340745 := by decide +kernel
private theorem b_3_3 : block 598 353 152 775 3 48 64 = 314226301 := by decide +kernel
private theorem b_3_4 : block 598 353 152 775 3 64 80 = 296448774 := by decide +kernel
private theorem b_3_5 : block 598 353 152 775 3 80 96 = 278045409 := by decide +kernel
private theorem b_3_6 : block 598 353 152 775 3 96 112 = 253240959 := by decide +kernel
private theorem b_3_7 : block 598 353 152 775 3 112 128 = 219247528 := by decide +kernel
private theorem b_3_8 : block 598 353 152 775 3 128 144 = 173599847 := by decide +kernel
private theorem b_3_9 : block 598 353 152 775 3 144 150 = 50525780 := by decide +kernel
private theorem row_3 : row 598 353 152 775 3 = 2640749854 := by
  rw [row_eq_block 598 353 152 775 3]
  have h0 : block 598 353 152 775 3 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 3 0 16 = 370075325 := advance (by decide) h0 b_3_0
  have h2 : block 598 353 152 775 3 0 32 = 722074511 := advance (by decide) h1 b_3_1
  have h3 : block 598 353 152 775 3 0 48 = 1055415256 := advance (by decide) h2 b_3_2
  have h4 : block 598 353 152 775 3 0 64 = 1369641557 := advance (by decide) h3 b_3_3
  have h5 : block 598 353 152 775 3 0 80 = 1666090331 := advance (by decide) h4 b_3_4
  have h6 : block 598 353 152 775 3 0 96 = 1944135740 := advance (by decide) h5 b_3_5
  have h7 : block 598 353 152 775 3 0 112 = 2197376699 := advance (by decide) h6 b_3_6
  have h8 : block 598 353 152 775 3 0 128 = 2416624227 := advance (by decide) h7 b_3_7
  have h9 : block 598 353 152 775 3 0 144 = 2590224074 := advance (by decide) h8 b_3_8
  have h10 : block 598 353 152 775 3 0 150 = 2640749854 := advance (by decide) h9 b_3_9
  exact h10
private theorem b_4_0 : block 598 353 152 775 4 0 16 = 369181935 := by decide +kernel
private theorem b_4_1 : block 598 353 152 775 4 16 32 = 350978308 := by decide +kernel
private theorem b_4_2 : block 598 353 152 775 4 32 48 = 332139813 := by decide +kernel
private theorem b_4_3 : block 598 353 152 775 4 48 64 = 312794279 := by decide +kernel
private theorem b_4_4 : block 598 353 152 775 4 64 80 = 294735301 := by decide +kernel
private theorem b_4_5 : block 598 353 152 775 4 80 96 = 275791441 := by decide +kernel
private theorem b_4_6 : block 598 353 152 775 4 96 112 = 250180591 := by decide +kernel
private theorem b_4_7 : block 598 353 152 775 4 112 128 = 215153432 := by decide +kernel
private theorem b_4_8 : block 598 353 152 775 4 128 144 = 168244690 := by decide +kernel
private theorem b_4_9 : block 598 353 152 775 4 144 149 = 40753621 := by decide +kernel
private theorem row_4 : row 598 353 152 775 4 = 2609953411 := by
  rw [row_eq_block 598 353 152 775 4]
  have h0 : block 598 353 152 775 4 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 4 0 16 = 369181935 := advance (by decide) h0 b_4_0
  have h2 : block 598 353 152 775 4 0 32 = 720160243 := advance (by decide) h1 b_4_1
  have h3 : block 598 353 152 775 4 0 48 = 1052300056 := advance (by decide) h2 b_4_2
  have h4 : block 598 353 152 775 4 0 64 = 1365094335 := advance (by decide) h3 b_4_3
  have h5 : block 598 353 152 775 4 0 80 = 1659829636 := advance (by decide) h4 b_4_4
  have h6 : block 598 353 152 775 4 0 96 = 1935621077 := advance (by decide) h5 b_4_5
  have h7 : block 598 353 152 775 4 0 112 = 2185801668 := advance (by decide) h6 b_4_6
  have h8 : block 598 353 152 775 4 0 128 = 2400955100 := advance (by decide) h7 b_4_7
  have h9 : block 598 353 152 775 4 0 144 = 2569199790 := advance (by decide) h8 b_4_8
  have h10 : block 598 353 152 775 4 0 149 = 2609953411 := advance (by decide) h9 b_4_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (2 + r)) 3 = 7922309132 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (2 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (2 + r)) 1 = 2671605867 := advanceRow h0 row_2
  have h2 : sumTo (fun r => row 598 353 152 775 (2 + r)) 2 = 5312355721 := advanceRow h1 row_3
  have h3 : sumTo (fun r => row 598 353 152 775 (2 + r)) 3 = 7922309132 := advanceRow h2 row_4
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank1
