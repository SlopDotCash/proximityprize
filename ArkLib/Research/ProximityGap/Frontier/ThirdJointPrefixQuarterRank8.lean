/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 12..13 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank8
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_12_0 : block 541 437 194 943 12 0 16 = 308733578 := by decide +kernel
private theorem b_12_1 : block 541 437 194 943 12 16 32 = 291584731 := by decide +kernel
private theorem b_12_2 : block 541 437 194 943 12 32 48 = 275666055 := by decide +kernel
private theorem b_12_3 : block 541 437 194 943 12 48 64 = 260861638 := by decide +kernel
private theorem b_12_4 : block 541 437 194 943 12 64 80 = 247080937 := by decide +kernel
private theorem b_12_5 : block 541 437 194 943 12 80 96 = 235004093 := by decide +kernel
private theorem b_12_6 : block 541 437 194 943 12 96 112 = 223969816 := by decide +kernel
private theorem b_12_7 : block 541 437 194 943 12 112 128 = 210237151 := by decide +kernel
private theorem b_12_8 : block 541 437 194 943 12 128 144 = 191174225 := by decide +kernel
private theorem b_12_9 : block 541 437 194 943 12 144 160 = 164333320 := by decide +kernel
private theorem b_12_10 : block 541 437 194 943 12 160 176 = 127249544 := by decide +kernel
private theorem b_12_11 : block 541 437 194 943 12 176 183 = 40847520 := by decide +kernel
private theorem row_12 : row 541 437 194 943 12 = 2576742608 := by
  rw [row_eq_block 541 437 194 943 12]
  have h0 : block 541 437 194 943 12 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 12 0 16 = 308733578 := advance (by decide) h0 b_12_0
  have h2 : block 541 437 194 943 12 0 32 = 600318309 := advance (by decide) h1 b_12_1
  have h3 : block 541 437 194 943 12 0 48 = 875984364 := advance (by decide) h2 b_12_2
  have h4 : block 541 437 194 943 12 0 64 = 1136846002 := advance (by decide) h3 b_12_3
  have h5 : block 541 437 194 943 12 0 80 = 1383926939 := advance (by decide) h4 b_12_4
  have h6 : block 541 437 194 943 12 0 96 = 1618931032 := advance (by decide) h5 b_12_5
  have h7 : block 541 437 194 943 12 0 112 = 1842900848 := advance (by decide) h6 b_12_6
  have h8 : block 541 437 194 943 12 0 128 = 2053137999 := advance (by decide) h7 b_12_7
  have h9 : block 541 437 194 943 12 0 144 = 2244312224 := advance (by decide) h8 b_12_8
  have h10 : block 541 437 194 943 12 0 160 = 2408645544 := advance (by decide) h9 b_12_9
  have h11 : block 541 437 194 943 12 0 176 = 2535895088 := advance (by decide) h10 b_12_10
  have h12 : block 541 437 194 943 12 0 183 = 2576742608 := advance (by decide) h11 b_12_11
  exact h12
private theorem b_13_0 : block 541 437 194 943 13 0 16 = 307182159 := by decide +kernel
private theorem b_13_1 : block 541 437 194 943 13 16 32 = 290236909 := by decide +kernel
private theorem b_13_2 : block 541 437 194 943 13 32 48 = 274467395 := by decide +kernel
private theorem b_13_3 : block 541 437 194 943 13 48 64 = 259757528 := by decide +kernel
private theorem b_13_4 : block 541 437 194 943 13 64 80 = 246017063 := by decide +kernel
private theorem b_13_5 : block 541 437 194 943 13 80 96 = 233930161 := by decide +kernel
private theorem b_13_6 : block 541 437 194 943 13 96 112 = 222707288 := by decide +kernel
private theorem b_13_7 : block 541 437 194 943 13 112 128 = 208541471 := by decide +kernel
private theorem b_13_8 : block 541 437 194 943 13 128 144 = 188816017 := by decide +kernel
private theorem b_13_9 : block 541 437 194 943 13 144 160 = 161083208 := by decide +kernel
private theorem b_13_10 : block 541 437 194 943 13 160 176 = 122878152 := by decide +kernel
private theorem b_13_11 : block 541 437 194 943 13 176 182 = 33663882 := by decide +kernel
private theorem row_13 : row 541 437 194 943 13 = 2549281233 := by
  rw [row_eq_block 541 437 194 943 13]
  have h0 : block 541 437 194 943 13 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 13 0 16 = 307182159 := advance (by decide) h0 b_13_0
  have h2 : block 541 437 194 943 13 0 32 = 597419068 := advance (by decide) h1 b_13_1
  have h3 : block 541 437 194 943 13 0 48 = 871886463 := advance (by decide) h2 b_13_2
  have h4 : block 541 437 194 943 13 0 64 = 1131643991 := advance (by decide) h3 b_13_3
  have h5 : block 541 437 194 943 13 0 80 = 1377661054 := advance (by decide) h4 b_13_4
  have h6 : block 541 437 194 943 13 0 96 = 1611591215 := advance (by decide) h5 b_13_5
  have h7 : block 541 437 194 943 13 0 112 = 1834298503 := advance (by decide) h6 b_13_6
  have h8 : block 541 437 194 943 13 0 128 = 2042839974 := advance (by decide) h7 b_13_7
  have h9 : block 541 437 194 943 13 0 144 = 2231655991 := advance (by decide) h8 b_13_8
  have h10 : block 541 437 194 943 13 0 160 = 2392739199 := advance (by decide) h9 b_13_9
  have h11 : block 541 437 194 943 13 0 176 = 2515617351 := advance (by decide) h10 b_13_10
  have h12 : block 541 437 194 943 13 0 182 = 2549281233 := advance (by decide) h11 b_13_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (12 + r)) 2 = 5126023841 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (12 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (12 + r)) 1 = 2576742608 := advanceRow h0 row_12
  have h2 : sumTo (fun r => row 541 437 194 943 (12 + r)) 2 = 5126023841 := advanceRow h1 row_13
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank8
