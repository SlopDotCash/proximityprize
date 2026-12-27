/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 8..10 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank3
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_8_0 : block 598 353 152 775 8 0 16 = 365614615 := by decide +kernel
private theorem b_8_1 : block 598 353 152 775 8 16 32 = 346801196 := by decide +kernel
private theorem b_8_2 : block 598 353 152 775 8 32 48 = 327142645 := by decide +kernel
private theorem b_8_3 : block 598 353 152 775 8 48 64 = 306772911 := by decide +kernel
private theorem b_8_4 : block 598 353 152 775 8 64 80 = 287455079 := by decide +kernel
private theorem b_8_5 : block 598 353 152 775 8 80 96 = 266123889 := by decide +kernel
private theorem b_8_6 : block 598 353 152 775 8 96 112 = 237085199 := by decide +kernel
private theorem b_8_7 : block 598 353 152 775 8 112 128 = 197720888 := by decide +kernel
private theorem b_8_8 : block 598 353 152 775 8 128 144 = 145565523 := by decide +kernel
private theorem b_8_9 : block 598 353 152 775 8 144 145 = 7030741 := by decide +kernel
private theorem row_8 : row 598 353 152 775 8 = 2487312686 := by
  rw [row_eq_block 598 353 152 775 8]
  have h0 : block 598 353 152 775 8 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 8 0 16 = 365614615 := advance (by decide) h0 b_8_0
  have h2 : block 598 353 152 775 8 0 32 = 712415811 := advance (by decide) h1 b_8_1
  have h3 : block 598 353 152 775 8 0 48 = 1039558456 := advance (by decide) h2 b_8_2
  have h4 : block 598 353 152 775 8 0 64 = 1346331367 := advance (by decide) h3 b_8_3
  have h5 : block 598 353 152 775 8 0 80 = 1633786446 := advance (by decide) h4 b_8_4
  have h6 : block 598 353 152 775 8 0 96 = 1899910335 := advance (by decide) h5 b_8_5
  have h7 : block 598 353 152 775 8 0 112 = 2136995534 := advance (by decide) h6 b_8_6
  have h8 : block 598 353 152 775 8 0 128 = 2334716422 := advance (by decide) h7 b_8_7
  have h9 : block 598 353 152 775 8 0 144 = 2480281945 := advance (by decide) h8 b_8_8
  have h10 : block 598 353 152 775 8 0 145 = 2487312686 := advance (by decide) h9 b_8_9
  exact h10
private theorem b_9_0 : block 598 353 152 775 9 0 16 = 364717785 := by decide +kernel
private theorem b_9_1 : block 598 353 152 775 9 16 32 = 345726958 := by decide +kernel
private theorem b_9_2 : block 598 353 152 775 9 32 48 = 325838433 := by decide +kernel
private theorem b_9_3 : block 598 353 152 775 9 48 64 = 305187689 := by decide +kernel
private theorem b_9_4 : block 598 353 152 775 9 64 80 = 285519871 := by decide +kernel
private theorem b_9_5 : block 598 353 152 775 9 80 96 = 263535281 := by decide +kernel
private theorem b_9_6 : block 598 353 152 775 9 96 112 = 233589071 := by decide +kernel
private theorem b_9_7 : block 598 353 152 775 9 112 128 = 193089912 := by decide +kernel
private theorem b_9_8 : block 598 353 152 775 9 128 144 = 139572260 := by decide +kernel
private theorem row_9 : row 598 353 152 775 9 = 2456777260 := by
  rw [row_eq_block 598 353 152 775 9]
  have h0 : block 598 353 152 775 9 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 9 0 16 = 364717785 := advance (by decide) h0 b_9_0
  have h2 : block 598 353 152 775 9 0 32 = 710444743 := advance (by decide) h1 b_9_1
  have h3 : block 598 353 152 775 9 0 48 = 1036283176 := advance (by decide) h2 b_9_2
  have h4 : block 598 353 152 775 9 0 64 = 1341470865 := advance (by decide) h3 b_9_3
  have h5 : block 598 353 152 775 9 0 80 = 1626990736 := advance (by decide) h4 b_9_4
  have h6 : block 598 353 152 775 9 0 96 = 1890526017 := advance (by decide) h5 b_9_5
  have h7 : block 598 353 152 775 9 0 112 = 2124115088 := advance (by decide) h6 b_9_6
  have h8 : block 598 353 152 775 9 0 128 = 2317205000 := advance (by decide) h7 b_9_7
  have h9 : block 598 353 152 775 9 0 144 = 2456777260 := advance (by decide) h8 b_9_8
  exact h9
private theorem b_10_0 : block 598 353 152 775 10 0 16 = 363816331 := by decide +kernel
private theorem b_10_1 : block 598 353 152 775 10 16 32 = 344638112 := by decide +kernel
private theorem b_10_2 : block 598 353 152 775 10 32 48 = 324509629 := by decide +kernel
private theorem b_10_3 : block 598 353 152 775 10 48 64 = 303567891 := by decide +kernel
private theorem b_10_4 : block 598 353 152 775 10 64 80 = 283535111 := by decide +kernel
private theorem b_10_5 : block 598 353 152 775 10 80 96 = 260874465 := by decide +kernel
private theorem b_10_6 : block 598 353 152 775 10 96 112 = 230000511 := by decide +kernel
private theorem b_10_7 : block 598 353 152 775 10 112 128 = 188346280 := by decide +kernel
private theorem b_10_8 : block 598 353 152 775 10 128 143 = 126999266 := by decide +kernel
private theorem row_10 : row 598 353 152 775 10 = 2426287596 := by
  rw [row_eq_block 598 353 152 775 10]
  have h0 : block 598 353 152 775 10 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 10 0 16 = 363816331 := advance (by decide) h0 b_10_0
  have h2 : block 598 353 152 775 10 0 32 = 708454443 := advance (by decide) h1 b_10_1
  have h3 : block 598 353 152 775 10 0 48 = 1032964072 := advance (by decide) h2 b_10_2
  have h4 : block 598 353 152 775 10 0 64 = 1336531963 := advance (by decide) h3 b_10_3
  have h5 : block 598 353 152 775 10 0 80 = 1620067074 := advance (by decide) h4 b_10_4
  have h6 : block 598 353 152 775 10 0 96 = 1880941539 := advance (by decide) h5 b_10_5
  have h7 : block 598 353 152 775 10 0 112 = 2110942050 := advance (by decide) h6 b_10_6
  have h8 : block 598 353 152 775 10 0 128 = 2299288330 := advance (by decide) h7 b_10_7
  have h9 : block 598 353 152 775 10 0 143 = 2426287596 := advance (by decide) h8 b_10_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (8 + r)) 3 = 7370377542 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (8 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (8 + r)) 1 = 2487312686 := advanceRow h0 row_8
  have h2 : sumTo (fun r => row 598 353 152 775 (8 + r)) 2 = 4944089946 := advanceRow h1 row_9
  have h3 : sumTo (fun r => row 598 353 152 775 (8 + r)) 3 = 7370377542 := advanceRow h2 row_10
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank3
