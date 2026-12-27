/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 42..43 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank34
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_42_0 : block 530 525 231 1220 42 0 16 = 293371856 := by decide +kernel
private theorem b_42_1 : block 530 525 231 1220 42 16 32 = 276496080 := by decide +kernel
private theorem b_42_2 : block 530 525 231 1220 42 32 48 = 260934309 := by decide +kernel
private theorem b_42_3 : block 530 525 231 1220 42 48 64 = 246570331 := by decide +kernel
private theorem b_42_4 : block 530 525 231 1220 42 64 80 = 233287824 := by decide +kernel
private theorem b_42_5 : block 530 525 231 1220 42 80 96 = 221069514 := by decide +kernel
private theorem b_42_6 : block 530 525 231 1220 42 96 112 = 209888743 := by decide +kernel
private theorem b_42_7 : block 530 525 231 1220 42 112 128 = 196452953 := by decide +kernel
private theorem b_42_8 : block 530 525 231 1220 42 128 144 = 177894432 := by decide +kernel
private theorem b_42_9 : block 530 525 231 1220 42 144 160 = 151766503 := by decide +kernel
private theorem b_42_10 : block 530 525 231 1220 42 160 176 = 115622429 := by decide +kernel
private theorem b_42_11 : block 530 525 231 1220 42 176 190 = 61777730 := by decide +kernel
private theorem row_42 : row 530 525 231 1220 42 = 2445132704 := by
  rw [row_eq_block 530 525 231 1220 42]
  have h0 : block 530 525 231 1220 42 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 42 0 16 = 293371856 := advance (by decide) h0 b_42_0
  have h2 : block 530 525 231 1220 42 0 32 = 569867936 := advance (by decide) h1 b_42_1
  have h3 : block 530 525 231 1220 42 0 48 = 830802245 := advance (by decide) h2 b_42_2
  have h4 : block 530 525 231 1220 42 0 64 = 1077372576 := advance (by decide) h3 b_42_3
  have h5 : block 530 525 231 1220 42 0 80 = 1310660400 := advance (by decide) h4 b_42_4
  have h6 : block 530 525 231 1220 42 0 96 = 1531729914 := advance (by decide) h5 b_42_5
  have h7 : block 530 525 231 1220 42 0 112 = 1741618657 := advance (by decide) h6 b_42_6
  have h8 : block 530 525 231 1220 42 0 128 = 1938071610 := advance (by decide) h7 b_42_7
  have h9 : block 530 525 231 1220 42 0 144 = 2115966042 := advance (by decide) h8 b_42_8
  have h10 : block 530 525 231 1220 42 0 160 = 2267732545 := advance (by decide) h9 b_42_9
  have h11 : block 530 525 231 1220 42 0 176 = 2383354974 := advance (by decide) h10 b_42_10
  have h12 : block 530 525 231 1220 42 0 190 = 2445132704 := advance (by decide) h11 b_42_11
  exact h12
private theorem b_43_0 : block 530 525 231 1220 43 0 16 = 291793351 := by decide +kernel
private theorem b_43_1 : block 530 525 231 1220 43 16 32 = 275136786 := by decide +kernel
private theorem b_43_2 : block 530 525 231 1220 43 32 48 = 259739879 := by decide +kernel
private theorem b_43_3 : block 530 525 231 1220 43 48 64 = 245486151 := by decide +kernel
private theorem b_43_4 : block 530 525 231 1220 43 64 80 = 232259282 := by decide +kernel
private theorem b_43_5 : block 530 525 231 1220 43 80 96 = 220042989 := by decide +kernel
private theorem b_43_6 : block 530 525 231 1220 43 96 112 = 208717415 := by decide +kernel
private theorem b_43_7 : block 530 525 231 1220 43 112 128 = 194884313 := by decide +kernel
private theorem b_43_8 : block 530 525 231 1220 43 128 144 = 175699104 := by decide +kernel
private theorem b_43_9 : block 530 525 231 1220 43 144 160 = 148715111 := by decide +kernel
private theorem b_43_10 : block 530 525 231 1220 43 160 176 = 111485597 := by decide +kernel
private theorem b_43_11 : block 530 525 231 1220 43 176 189 = 54482363 := by decide +kernel
private theorem row_43 : row 530 525 231 1220 43 = 2418442341 := by
  rw [row_eq_block 530 525 231 1220 43]
  have h0 : block 530 525 231 1220 43 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 43 0 16 = 291793351 := advance (by decide) h0 b_43_0
  have h2 : block 530 525 231 1220 43 0 32 = 566930137 := advance (by decide) h1 b_43_1
  have h3 : block 530 525 231 1220 43 0 48 = 826670016 := advance (by decide) h2 b_43_2
  have h4 : block 530 525 231 1220 43 0 64 = 1072156167 := advance (by decide) h3 b_43_3
  have h5 : block 530 525 231 1220 43 0 80 = 1304415449 := advance (by decide) h4 b_43_4
  have h6 : block 530 525 231 1220 43 0 96 = 1524458438 := advance (by decide) h5 b_43_5
  have h7 : block 530 525 231 1220 43 0 112 = 1733175853 := advance (by decide) h6 b_43_6
  have h8 : block 530 525 231 1220 43 0 128 = 1928060166 := advance (by decide) h7 b_43_7
  have h9 : block 530 525 231 1220 43 0 144 = 2103759270 := advance (by decide) h8 b_43_8
  have h10 : block 530 525 231 1220 43 0 160 = 2252474381 := advance (by decide) h9 b_43_9
  have h11 : block 530 525 231 1220 43 0 176 = 2363959978 := advance (by decide) h10 b_43_10
  have h12 : block 530 525 231 1220 43 0 189 = 2418442341 := advance (by decide) h11 b_43_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (42 + r)) 2 = 4863575045 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (42 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (42 + r)) 1 = 2445132704 := advanceRow h0 row_42
  have h2 : sumTo (fun r => row 530 525 231 1220 (42 + r)) 2 = 4863575045 := advanceRow h1 row_43
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank34
