/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 28..29 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank16
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_28_0 : block 541 437 194 943 28 0 16 = 288406950 := by decide +kernel
private theorem b_28_1 : block 541 437 194 943 28 16 32 = 273289339 := by decide +kernel
private theorem b_28_2 : block 541 437 194 943 28 32 48 = 258528455 := by decide +kernel
private theorem b_28_3 : block 541 437 194 943 28 48 64 = 244008038 := by decide +kernel
private theorem b_28_4 : block 541 437 194 943 28 64 80 = 229642313 := by decide +kernel
private theorem b_28_5 : block 541 437 194 943 28 80 96 = 215811221 := by decide +kernel
private theorem b_28_6 : block 541 437 194 943 28 96 112 = 199234968 := by decide +kernel
private theorem b_28_7 : block 541 437 194 943 28 112 128 = 176114271 := by decide +kernel
private theorem b_28_8 : block 541 437 194 943 28 128 144 = 143993297 := by decide +kernel
private theorem b_28_9 : block 541 437 194 943 28 144 160 = 100424328 := by decide +kernel
private theorem b_28_10 : block 541 437 194 943 28 160 167 = 26769904 := by decide +kernel
private theorem row_28 : row 541 437 194 943 28 = 2156223084 := by
  rw [row_eq_block 541 437 194 943 28]
  have h0 : block 541 437 194 943 28 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 28 0 16 = 288406950 := advance (by decide) h0 b_28_0
  have h2 : block 541 437 194 943 28 0 32 = 561696289 := advance (by decide) h1 b_28_1
  have h3 : block 541 437 194 943 28 0 48 = 820224744 := advance (by decide) h2 b_28_2
  have h4 : block 541 437 194 943 28 0 64 = 1064232782 := advance (by decide) h3 b_28_3
  have h5 : block 541 437 194 943 28 0 80 = 1293875095 := advance (by decide) h4 b_28_4
  have h6 : block 541 437 194 943 28 0 96 = 1509686316 := advance (by decide) h5 b_28_5
  have h7 : block 541 437 194 943 28 0 112 = 1708921284 := advance (by decide) h6 b_28_6
  have h8 : block 541 437 194 943 28 0 128 = 1885035555 := advance (by decide) h7 b_28_7
  have h9 : block 541 437 194 943 28 0 144 = 2029028852 := advance (by decide) h8 b_28_8
  have h10 : block 541 437 194 943 28 0 160 = 2129453180 := advance (by decide) h9 b_28_9
  have h11 : block 541 437 194 943 28 0 167 = 2156223084 := advance (by decide) h10 b_28_10
  exact h11
private theorem b_29_0 : block 541 437 194 943 29 0 16 = 287394232 := by decide +kernel
private theorem b_29_1 : block 541 437 194 943 29 16 32 = 272316557 := by decide +kernel
private theorem b_29_2 : block 541 437 194 943 29 32 48 = 257540995 := by decide +kernel
private theorem b_29_3 : block 541 437 194 943 29 48 64 = 242951288 := by decide +kernel
private theorem b_29_4 : block 541 437 194 943 29 64 80 = 228461959 := by decide +kernel
private theorem b_29_5 : block 541 437 194 943 29 80 96 = 214391049 := by decide +kernel
private theorem b_29_6 : block 541 437 194 943 29 96 112 = 197286616 := by decide +kernel
private theorem b_29_7 : block 541 437 194 943 29 112 128 = 173405087 := by decide +kernel
private theorem b_29_8 : block 541 437 194 943 29 128 144 = 140293905 := by decide +kernel
private theorem b_29_9 : block 541 437 194 943 29 144 160 = 95505352 := by decide +kernel
private theorem b_29_10 : block 541 437 194 943 29 160 166 = 21460266 := by decide +kernel
private theorem row_29 : row 541 437 194 943 29 = 2131007306 := by
  rw [row_eq_block 541 437 194 943 29]
  have h0 : block 541 437 194 943 29 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 29 0 16 = 287394232 := advance (by decide) h0 b_29_0
  have h2 : block 541 437 194 943 29 0 32 = 559710789 := advance (by decide) h1 b_29_1
  have h3 : block 541 437 194 943 29 0 48 = 817251784 := advance (by decide) h2 b_29_2
  have h4 : block 541 437 194 943 29 0 64 = 1060203072 := advance (by decide) h3 b_29_3
  have h5 : block 541 437 194 943 29 0 80 = 1288665031 := advance (by decide) h4 b_29_4
  have h6 : block 541 437 194 943 29 0 96 = 1503056080 := advance (by decide) h5 b_29_5
  have h7 : block 541 437 194 943 29 0 112 = 1700342696 := advance (by decide) h6 b_29_6
  have h8 : block 541 437 194 943 29 0 128 = 1873747783 := advance (by decide) h7 b_29_7
  have h9 : block 541 437 194 943 29 0 144 = 2014041688 := advance (by decide) h8 b_29_8
  have h10 : block 541 437 194 943 29 0 160 = 2109547040 := advance (by decide) h9 b_29_9
  have h11 : block 541 437 194 943 29 0 166 = 2131007306 := advance (by decide) h10 b_29_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (28 + r)) 2 = 4287230390 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (28 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (28 + r)) 1 = 2156223084 := advanceRow h0 row_28
  have h2 : sumTo (fun r => row 541 437 194 943 (28 + r)) 2 = 4287230390 := advanceRow h1 row_29
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank16
