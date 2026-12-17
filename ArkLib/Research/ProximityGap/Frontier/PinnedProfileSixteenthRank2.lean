/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank1

/-! Kernel values of local-rank upper-bound slices 7 through 10.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_7 : row 7 = 303189564 := by decide +kernel
private theorem row_8 : row 8 = 298195669 := by decide +kernel
private theorem row_9 : row 9 = 293251521 := by decide +kernel
private theorem row_10 : row 10 = 288339031 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (7 + a)) 4 = 1182975785 := by
  norm_num only [sumTo, row_7, row_8, row_9, row_10]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank2
