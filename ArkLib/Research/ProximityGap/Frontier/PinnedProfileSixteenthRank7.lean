/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank6

/-! Kernel values of local-rank upper-bound slices 33 through 40.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank7
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_33 : row 33 = 186822203 := by decide +kernel
private theorem row_34 : row 34 = 182924155 := by decide +kernel
private theorem row_35 : row 35 = 179083922 := by decide +kernel
private theorem row_36 : row 36 = 175283803 := by decide +kernel
private theorem row_37 : row 37 = 171543641 := by decide +kernel
private theorem row_38 : row 38 = 167845699 := by decide +kernel
private theorem row_39 : row 39 = 164210108 := by decide +kernel
private theorem row_40 : row 40 = 160619077 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (33 + a)) 8 = 1388332608 := by
  norm_num only [sumTo, row_33, row_34, row_35, row_36, row_37, row_38, row_39, row_40]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank7
