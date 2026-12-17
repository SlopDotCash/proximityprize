/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank2

/-! Kernel values of local-rank upper-bound slices 11 through 14.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_11 : row 11 = 283476288 := by decide +kernel
private theorem row_12 : row 12 = 278645203 := by decide +kernel
private theorem row_13 : row 13 = 273863865 := by decide +kernel
private theorem row_14 : row 14 = 269114185 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (11 + a)) 4 = 1105099541 := by
  norm_num only [sumTo, row_11, row_12, row_13, row_14]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank3
