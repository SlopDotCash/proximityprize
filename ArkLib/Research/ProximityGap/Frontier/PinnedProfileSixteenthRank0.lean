/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of local-rank upper-bound slices 0 through 2.
The block values are summed by the profile theorem. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 339250321 := by decide +kernel
private theorem row_1 : row 1 = 333980553 := by decide +kernel
private theorem row_2 : row 2 = 328742443 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (0 + a)) 3 = 1001973317 := by
  norm_num only [sumTo, row_0, row_1, row_2]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank0
