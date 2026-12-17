/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank5

/-! Kernel values of local-rank upper-bound slices 26 through 32.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_26 : row 26 = 215357383 := by decide +kernel
private theorem row_27 : row 27 = 211152146 := by decide +kernel
private theorem row_28 : row 28 = 206980939 := by decide +kernel
private theorem row_29 : row 29 = 202862633 := by decide +kernel
private theorem row_30 : row 30 = 198779527 := by decide +kernel
private theorem row_31 : row 31 = 194750708 := by decide +kernel
private theorem row_32 : row 32 = 190758493 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (26 + a)) 7 = 1420641829 := by
  norm_num only [sumTo, row_26, row_27, row_28, row_29, row_30, row_31, row_32]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank6
