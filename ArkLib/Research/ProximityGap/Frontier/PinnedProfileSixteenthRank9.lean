/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank8

/-! Kernel values of local-rank upper-bound slices 52 through 71.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank9
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_52 : row 52 = 121154278 := by decide +kernel
private theorem row_53 : row 53 = 118090416 := by decide +kernel
private theorem row_54 : row 54 = 115040250 := by decide +kernel
private theorem row_55 : row 55 = 112023199 := by decide +kernel
private theorem row_56 : row 56 = 109016817 := by decide +kernel
private theorem row_57 : row 57 = 106041153 := by decide +kernel
private theorem row_58 : row 58 = 103073725 := by decide +kernel
private theorem row_59 : row 59 = 100135230 := by decide +kernel
private theorem row_60 : row 60 = 97203132 := by decide +kernel
private theorem row_61 : row 61 = 94298794 := by decide +kernel
private theorem row_62 : row 62 = 91399608 := by decide +kernel
private theorem row_63 : row 63 = 88527621 := by decide +kernel
private theorem row_64 : row 64 = 85660135 := by decide +kernel
private theorem row_65 : row 65 = 82819899 := by decide +kernel
private theorem row_66 : row 66 = 79984107 := by decide +kernel
private theorem row_67 : row 67 = 77176228 := by decide +kernel
private theorem row_68 : row 68 = 74373330 := by decide +kernel
private theorem row_69 : row 69 = 71599620 := by decide +kernel
private theorem row_70 : row 70 = 68832022 := by decide +kernel
private theorem row_71 : row 71 = 66095499 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (52 + a)) 20 = 1862545063 := by
  norm_num only [sumTo, row_52, row_53, row_54, row_55, row_56, row_57, row_58, row_59,
    row_60, row_61, row_62, row_63, row_64, row_65, row_66, row_67, row_68, row_69, row_70,
    row_71]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank9
