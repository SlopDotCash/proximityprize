/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 24..25 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank14
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_24_0 : block 541 437 194 943 24 0 16 = 292707262 := by decide +kernel
private theorem b_24_1 : block 541 437 194 943 24 16 32 = 277327507 := by decide +kernel
private theorem b_24_2 : block 541 437 194 943 24 32 48 = 262522935 := by decide +kernel
private theorem b_24_3 : block 541 437 194 943 24 48 64 = 248177278 := by decide +kernel
private theorem b_24_4 : block 541 437 194 943 24 64 80 = 234203569 := by decide +kernel
private theorem b_24_5 : block 541 437 194 943 24 80 96 = 221161339 := by decide +kernel
private theorem b_24_6 : block 541 437 194 943 24 96 112 = 206483256 := by decide +kernel
private theorem b_24_7 : block 541 437 194 943 24 112 128 = 186201087 := by decide +kernel
private theorem b_24_8 : block 541 437 194 943 24 128 144 = 157836145 := by decide +kernel
private theorem b_24_9 : block 541 437 194 943 24 144 160 = 118940712 := by decide +kernel
private theorem b_24_10 : block 541 437 194 943 24 160 171 = 52557186 := by decide +kernel
private theorem row_24 : row 541 437 194 943 24 = 2258118276 := by
  rw [row_eq_block 541 437 194 943 24]
  have h0 : block 541 437 194 943 24 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 24 0 16 = 292707262 := advance (by decide) h0 b_24_0
  have h2 : block 541 437 194 943 24 0 32 = 570034769 := advance (by decide) h1 b_24_1
  have h3 : block 541 437 194 943 24 0 48 = 832557704 := advance (by decide) h2 b_24_2
  have h4 : block 541 437 194 943 24 0 64 = 1080734982 := advance (by decide) h3 b_24_3
  have h5 : block 541 437 194 943 24 0 80 = 1314938551 := advance (by decide) h4 b_24_4
  have h6 : block 541 437 194 943 24 0 96 = 1536099890 := advance (by decide) h5 b_24_5
  have h7 : block 541 437 194 943 24 0 112 = 1742583146 := advance (by decide) h6 b_24_6
  have h8 : block 541 437 194 943 24 0 128 = 1928784233 := advance (by decide) h7 b_24_7
  have h9 : block 541 437 194 943 24 0 144 = 2086620378 := advance (by decide) h8 b_24_8
  have h10 : block 541 437 194 943 24 0 160 = 2205561090 := advance (by decide) h9 b_24_9
  have h11 : block 541 437 194 943 24 0 171 = 2258118276 := advance (by decide) h10 b_24_10
  exact h11
private theorem b_25_0 : block 541 437 194 943 25 0 16 = 291592080 := by decide +kernel
private theorem b_25_1 : block 541 437 194 943 25 16 32 = 276293221 := by decide +kernel
private theorem b_25_2 : block 541 437 194 943 25 32 48 = 261514931 := by decide +kernel
private theorem b_25_3 : block 541 437 194 943 25 48 64 = 247140944 := by decide +kernel
private theorem b_25_4 : block 541 437 194 943 25 64 80 = 233084591 := by decide +kernel
private theorem b_25_5 : block 541 437 194 943 25 80 96 = 219869727 := by decide +kernel
private theorem b_25_6 : block 541 437 194 943 25 96 112 = 204749368 := by decide +kernel
private theorem b_25_7 : block 541 437 194 943 25 112 128 = 183788287 := by decide +kernel
private theorem b_25_8 : block 541 437 194 943 25 128 144 = 154515057 := by decide +kernel
private theorem b_25_9 : block 541 437 194 943 25 144 160 = 114481960 := by decide +kernel
private theorem b_25_10 : block 541 437 194 943 25 160 170 = 45449240 := by decide +kernel
private theorem row_25 : row 541 437 194 943 25 = 2232479406 := by
  rw [row_eq_block 541 437 194 943 25]
  have h0 : block 541 437 194 943 25 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 25 0 16 = 291592080 := advance (by decide) h0 b_25_0
  have h2 : block 541 437 194 943 25 0 32 = 567885301 := advance (by decide) h1 b_25_1
  have h3 : block 541 437 194 943 25 0 48 = 829400232 := advance (by decide) h2 b_25_2
  have h4 : block 541 437 194 943 25 0 64 = 1076541176 := advance (by decide) h3 b_25_3
  have h5 : block 541 437 194 943 25 0 80 = 1309625767 := advance (by decide) h4 b_25_4
  have h6 : block 541 437 194 943 25 0 96 = 1529495494 := advance (by decide) h5 b_25_5
  have h7 : block 541 437 194 943 25 0 112 = 1734244862 := advance (by decide) h6 b_25_6
  have h8 : block 541 437 194 943 25 0 128 = 1918033149 := advance (by decide) h7 b_25_7
  have h9 : block 541 437 194 943 25 0 144 = 2072548206 := advance (by decide) h8 b_25_8
  have h10 : block 541 437 194 943 25 0 160 = 2187030166 := advance (by decide) h9 b_25_9
  have h11 : block 541 437 194 943 25 0 170 = 2232479406 := advance (by decide) h10 b_25_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (24 + r)) 2 = 4490597682 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (24 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (24 + r)) 1 = 2258118276 := advanceRow h0 row_24
  have h2 : sumTo (fun r => row 541 437 194 943 (24 + r)) 2 = 4490597682 := advanceRow h1 row_25
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank14
