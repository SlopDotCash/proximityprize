/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 14..16 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank5
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_14_0 : block 598 353 152 775 14 0 16 = 360138035 := by decide +kernel
private theorem b_14_1 : block 598 353 152 775 14 16 32 = 340110408 := by decide +kernel
private theorem b_14_2 : block 598 353 152 775 14 32 48 = 318922253 := by decide +kernel
private theorem b_14_3 : block 598 353 152 775 14 48 64 = 296716699 := by decide +kernel
private theorem b_14_4 : block 598 353 152 775 14 64 80 = 275064741 := by decide +kernel
private theorem b_14_5 : block 598 353 152 775 14 80 96 = 249473921 := by decide +kernel
private theorem b_14_6 : block 598 353 152 775 14 96 112 = 214686751 := by decide +kernel
private theorem b_14_7 : block 598 353 152 775 14 112 128 = 168209992 := by decide +kernel
private theorem b_14_8 : block 598 353 152 775 14 128 139 = 81428967 := by decide +kernel
private theorem row_14 : row 598 353 152 775 14 = 2304751767 := by
  rw [row_eq_block 598 353 152 775 14]
  have h0 : block 598 353 152 775 14 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 14 0 16 = 360138035 := advance (by decide) h0 b_14_0
  have h2 : block 598 353 152 775 14 0 32 = 700248443 := advance (by decide) h1 b_14_1
  have h3 : block 598 353 152 775 14 0 48 = 1019170696 := advance (by decide) h2 b_14_2
  have h4 : block 598 353 152 775 14 0 64 = 1315887395 := advance (by decide) h3 b_14_3
  have h5 : block 598 353 152 775 14 0 80 = 1590952136 := advance (by decide) h4 b_14_4
  have h6 : block 598 353 152 775 14 0 96 = 1840426057 := advance (by decide) h5 b_14_5
  have h7 : block 598 353 152 775 14 0 112 = 2055112808 := advance (by decide) h6 b_14_6
  have h8 : block 598 353 152 775 14 0 128 = 2223322800 := advance (by decide) h7 b_14_7
  have h9 : block 598 353 152 775 14 0 139 = 2304751767 := advance (by decide) h8 b_14_8
  exact h9
private theorem b_15_0 : block 598 353 152 775 15 0 16 = 359193781 := by decide +kernel
private theorem b_15_1 : block 598 353 152 775 15 16 32 = 338928842 := by decide +kernel
private theorem b_15_2 : block 598 353 152 775 15 32 48 = 317450809 := by decide +kernel
private theorem b_15_3 : block 598 353 152 775 15 48 64 = 294904341 := by decide +kernel
private theorem b_15_4 : block 598 353 152 775 15 64 80 = 272805206 := by decide +kernel
private theorem b_15_5 : block 598 353 152 775 15 80 96 = 246425665 := by decide +kernel
private theorem b_15_6 : block 598 353 152 775 15 96 112 = 210609631 := by decide +kernel
private theorem b_15_7 : block 598 353 152 775 15 112 128 = 162876680 := by decide +kernel
private theorem b_15_8 : block 598 353 152 775 15 128 138 = 71271020 := by decide +kernel
private theorem row_15 : row 598 353 152 775 15 = 2274465975 := by
  rw [row_eq_block 598 353 152 775 15]
  have h0 : block 598 353 152 775 15 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 15 0 16 = 359193781 := advance (by decide) h0 b_15_0
  have h2 : block 598 353 152 775 15 0 32 = 698122623 := advance (by decide) h1 b_15_1
  have h3 : block 598 353 152 775 15 0 48 = 1015573432 := advance (by decide) h2 b_15_2
  have h4 : block 598 353 152 775 15 0 64 = 1310477773 := advance (by decide) h3 b_15_3
  have h5 : block 598 353 152 775 15 0 80 = 1583282979 := advance (by decide) h4 b_15_4
  have h6 : block 598 353 152 775 15 0 96 = 1829708644 := advance (by decide) h5 b_15_5
  have h7 : block 598 353 152 775 15 0 112 = 2040318275 := advance (by decide) h6 b_15_6
  have h8 : block 598 353 152 775 15 0 128 = 2203194955 := advance (by decide) h7 b_15_7
  have h9 : block 598 353 152 775 15 0 138 = 2274465975 := advance (by decide) h8 b_15_8
  exact h9
private theorem b_16_0 : block 598 353 152 775 16 0 16 = 358237031 := by decide +kernel
private theorem b_16_1 : block 598 353 152 775 16 16 32 = 337724796 := by decide +kernel
private theorem b_16_2 : block 598 353 152 775 16 32 48 = 315946901 := by decide +kernel
private theorem b_16_3 : block 598 353 152 775 16 48 64 = 293049535 := by decide +kernel
private theorem b_16_4 : block 598 353 152 775 16 64 80 = 270485187 := by decide +kernel
private theorem b_16_5 : block 598 353 152 775 16 80 96 = 243294641 := by decide +kernel
private theorem b_16_6 : block 598 353 152 775 16 96 112 = 206429519 := by decide +kernel
private theorem b_16_7 : block 598 353 152 775 16 112 128 = 157420152 := by decide +kernel
private theorem b_16_8 : block 598 353 152 775 16 128 137 = 61629133 := by decide +kernel
private theorem row_16 : row 598 353 152 775 16 = 2244216895 := by
  rw [row_eq_block 598 353 152 775 16]
  have h0 : block 598 353 152 775 16 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 16 0 16 = 358237031 := advance (by decide) h0 b_16_0
  have h2 : block 598 353 152 775 16 0 32 = 695961827 := advance (by decide) h1 b_16_1
  have h3 : block 598 353 152 775 16 0 48 = 1011908728 := advance (by decide) h2 b_16_2
  have h4 : block 598 353 152 775 16 0 64 = 1304958263 := advance (by decide) h3 b_16_3
  have h5 : block 598 353 152 775 16 0 80 = 1575443450 := advance (by decide) h4 b_16_4
  have h6 : block 598 353 152 775 16 0 96 = 1818738091 := advance (by decide) h5 b_16_5
  have h7 : block 598 353 152 775 16 0 112 = 2025167610 := advance (by decide) h6 b_16_6
  have h8 : block 598 353 152 775 16 0 128 = 2182587762 := advance (by decide) h7 b_16_7
  have h9 : block 598 353 152 775 16 0 137 = 2244216895 := advance (by decide) h8 b_16_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (14 + r)) 3 = 6823434637 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (14 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (14 + r)) 1 = 2304751767 := advanceRow h0 row_14
  have h2 : sumTo (fun r => row 598 353 152 775 (14 + r)) 2 = 4579217742 := advanceRow h1 row_15
  have h3 : sumTo (fun r => row 598 353 152 775 (14 + r)) 3 = 6823434637 := advanceRow h2 row_16
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank5
