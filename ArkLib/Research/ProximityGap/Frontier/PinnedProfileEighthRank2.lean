/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank1

/-! Kernel values of local-rank upper-bound slices 10 through 15.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_10 : row 10 = 272161392 := by decide +kernel
private theorem row_11 : row 11 = 267092613 := by decide +kernel
private theorem row_12 : row 12 = 262085148 := by decide +kernel
private theorem row_13 : row 13 = 257118666 := by decide +kernel
private theorem row_14 : row 14 = 252215094 := by decide +kernel
private theorem row_15 : row 15 = 247354104 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (10 + a)) 6 = 1558027017 := by
  norm_num only [sumTo, row_10, row_11, row_12, row_13, row_14, row_15]

#print axioms block
end ProximityGap.PinnedProfileEighthRank2
