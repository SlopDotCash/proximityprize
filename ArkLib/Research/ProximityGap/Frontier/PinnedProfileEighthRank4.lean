/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank3

/-! Kernel values of local-rank upper-bound slices 23 through 31.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_23 : row 23 = 210546846 := by decide +kernel
private theorem row_24 : row 24 = 206224021 := by decide +kernel
private theorem row_25 : row 25 = 201951855 := by decide +kernel
private theorem row_26 : row 26 = 197748960 := by decide +kernel
private theorem row_27 : row 27 = 193589659 := by decide +kernel
private theorem row_28 : row 28 = 189493101 := by decide +kernel
private theorem row_29 : row 29 = 185433666 := by decide +kernel
private theorem row_30 : row 30 = 181431058 := by decide +kernel
private theorem row_31 : row 31 = 177459696 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (23 + a)) 9 = 1743878862 := by
  norm_num only [sumTo, row_23, row_24, row_25, row_26, row_27, row_28, row_29, row_30,
    row_31]

#print axioms block
end ProximityGap.PinnedProfileEighthRank4
