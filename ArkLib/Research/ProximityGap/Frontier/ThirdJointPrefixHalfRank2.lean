/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 5..7 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank2
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_5_0 : block 598 353 152 775 5 0 16 = 368290481 := by decide +kernel
private theorem b_5_1 : block 598 353 152 775 5 16 32 = 349949382 := by decide +kernel
private theorem b_5_2 : block 598 353 152 775 5 32 48 = 330920849 := by decide +kernel
private theorem b_5_3 : block 598 353 152 775 5 48 64 = 311334241 := by decide +kernel
private theorem b_5_4 : block 598 353 152 775 5 64 80 = 292980891 := by decide +kernel
private theorem b_5_5 : block 598 353 152 775 5 80 96 = 273474065 := by decide +kernel
private theorem b_5_6 : block 598 353 152 775 5 96 112 = 247036591 := by decide +kernel
private theorem b_5_7 : block 598 353 152 775 5 112 128 = 210955480 := by decide +kernel
private theorem b_5_8 : block 598 353 152 775 5 128 144 = 162765445 := by decide +kernel
private theorem b_5_9 : block 598 353 152 775 5 144 148 = 31506481 := by decide +kernel
private theorem row_5 : row 598 353 152 775 5 = 2579213906 := by
  rw [row_eq_block 598 353 152 775 5]
  have h0 : block 598 353 152 775 5 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 5 0 16 = 368290481 := advance (by decide) h0 b_5_0
  have h2 : block 598 353 152 775 5 0 32 = 718239863 := advance (by decide) h1 b_5_1
  have h3 : block 598 353 152 775 5 0 48 = 1049160712 := advance (by decide) h2 b_5_2
  have h4 : block 598 353 152 775 5 0 64 = 1360494953 := advance (by decide) h3 b_5_3
  have h5 : block 598 353 152 775 5 0 80 = 1653475844 := advance (by decide) h4 b_5_4
  have h6 : block 598 353 152 775 5 0 96 = 1926949909 := advance (by decide) h5 b_5_5
  have h7 : block 598 353 152 775 5 0 112 = 2173986500 := advance (by decide) h6 b_5_6
  have h8 : block 598 353 152 775 5 0 128 = 2384941980 := advance (by decide) h7 b_5_7
  have h9 : block 598 353 152 775 5 0 144 = 2547707425 := advance (by decide) h8 b_5_8
  have h10 : block 598 353 152 775 5 0 148 = 2579213906 := advance (by decide) h9 b_5_9
  exact h10
private theorem b_6_0 : block 598 353 152 775 6 0 16 = 367399651 := by decide +kernel
private theorem b_6_1 : block 598 353 152 775 6 16 32 = 348911096 := by decide +kernel
private theorem b_6_2 : block 598 353 152 775 6 32 48 = 329682541 := by decide +kernel
private theorem b_6_3 : block 598 353 152 775 6 48 64 = 309844875 := by decide +kernel
private theorem b_6_4 : block 598 353 152 775 6 64 80 = 291183857 := by decide +kernel
private theorem b_6_5 : block 598 353 152 775 6 80 96 = 271091521 := by decide +kernel
private theorem b_6_6 : block 598 353 152 775 6 96 112 = 243807199 := by decide +kernel
private theorem b_6_7 : block 598 353 152 775 6 112 128 = 206651912 := by decide +kernel
private theorem b_6_8 : block 598 353 152 775 6 128 144 = 157160347 := by decide +kernel
private theorem b_6_9 : block 598 353 152 775 6 144 147 = 22795841 := by decide +kernel
private theorem row_6 : row 598 353 152 775 6 = 2548528840 := by
  rw [row_eq_block 598 353 152 775 6]
  have h0 : block 598 353 152 775 6 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 6 0 16 = 367399651 := advance (by decide) h0 b_6_0
  have h2 : block 598 353 152 775 6 0 32 = 716310747 := advance (by decide) h1 b_6_1
  have h3 : block 598 353 152 775 6 0 48 = 1045993288 := advance (by decide) h2 b_6_2
  have h4 : block 598 353 152 775 6 0 64 = 1355838163 := advance (by decide) h3 b_6_3
  have h5 : block 598 353 152 775 6 0 80 = 1647022020 := advance (by decide) h4 b_6_4
  have h6 : block 598 353 152 775 6 0 96 = 1918113541 := advance (by decide) h5 b_6_5
  have h7 : block 598 353 152 775 6 0 112 = 2161920740 := advance (by decide) h6 b_6_6
  have h8 : block 598 353 152 775 6 0 128 = 2368572652 := advance (by decide) h7 b_6_7
  have h9 : block 598 353 152 775 6 0 144 = 2525732999 := advance (by decide) h8 b_6_8
  have h10 : block 598 353 152 775 6 0 147 = 2548528840 := advance (by decide) h9 b_6_9
  exact h10
private theorem b_7_0 : block 598 353 152 775 7 0 16 = 366508133 := by decide +kernel
private theorem b_7_1 : block 598 353 152 775 7 16 32 = 347862138 := by decide +kernel
private theorem b_7_2 : block 598 353 152 775 7 32 48 = 328423577 := by decide +kernel
private theorem b_7_3 : block 598 353 152 775 7 48 64 = 308324869 := by decide +kernel
private theorem b_7_4 : block 598 353 152 775 7 64 80 = 289342494 := by decide +kernel
private theorem b_7_5 : block 598 353 152 775 7 80 96 = 268642049 := by decide +kernel
private theorem b_7_6 : block 598 353 152 775 7 96 112 = 240490655 := by decide +kernel
private theorem b_7_7 : block 598 353 152 775 7 112 128 = 202240968 := by decide +kernel
private theorem b_7_8 : block 598 353 152 775 7 128 144 = 151427629 := by decide +kernel
private theorem b_7_9 : block 598 353 152 775 7 144 146 = 14633333 := by decide +kernel
private theorem row_7 : row 598 353 152 775 7 = 2517895845 := by
  rw [row_eq_block 598 353 152 775 7]
  have h0 : block 598 353 152 775 7 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 7 0 16 = 366508133 := advance (by decide) h0 b_7_0
  have h2 : block 598 353 152 775 7 0 32 = 714370271 := advance (by decide) h1 b_7_1
  have h3 : block 598 353 152 775 7 0 48 = 1042793848 := advance (by decide) h2 b_7_2
  have h4 : block 598 353 152 775 7 0 64 = 1351118717 := advance (by decide) h3 b_7_3
  have h5 : block 598 353 152 775 7 0 80 = 1640461211 := advance (by decide) h4 b_7_4
  have h6 : block 598 353 152 775 7 0 96 = 1909103260 := advance (by decide) h5 b_7_5
  have h7 : block 598 353 152 775 7 0 112 = 2149593915 := advance (by decide) h6 b_7_6
  have h8 : block 598 353 152 775 7 0 128 = 2351834883 := advance (by decide) h7 b_7_7
  have h9 : block 598 353 152 775 7 0 144 = 2503262512 := advance (by decide) h8 b_7_8
  have h10 : block 598 353 152 775 7 0 146 = 2517895845 := advance (by decide) h9 b_7_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (5 + r)) 3 = 7645638591 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (5 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (5 + r)) 1 = 2579213906 := advanceRow h0 row_5
  have h2 : sumTo (fun r => row 598 353 152 775 (5 + r)) 2 = 5127742746 := advanceRow h1 row_6
  have h3 : sumTo (fun r => row 598 353 152 775 (5 + r)) 3 = 7645638591 := advanceRow h2 row_7
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank2
