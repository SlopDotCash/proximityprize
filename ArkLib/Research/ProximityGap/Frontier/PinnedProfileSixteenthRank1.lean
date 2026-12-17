/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank0

/-! Kernel values of local-rank upper-bound slices 3 through 6.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_3 : row 3 = 323554080 := by decide +kernel
private theorem row_4 : row 4 = 318397375 := by decide +kernel
private theorem row_5 : row 5 = 313290417 := by decide +kernel
private theorem row_6 : row 6 = 308215117 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (3 + a)) 4 = 1263456989 := by
  norm_num only [sumTo, row_3, row_4, row_5, row_6]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank1
