/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank3

/-! Kernel values of local-rank upper-bound slices 15 through 19.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_15 : row 15 = 264414252 := by decide +kernel
private theorem row_16 : row 16 = 259745977 := by decide +kernel
private theorem row_17 : row 17 = 255127449 := by decide +kernel
private theorem row_18 : row 18 = 250540579 := by decide +kernel
private theorem row_19 : row 19 = 246003458 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (15 + a)) 5 = 1275831715 := by
  norm_num only [sumTo, row_15, row_16, row_17, row_18, row_19]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank4
