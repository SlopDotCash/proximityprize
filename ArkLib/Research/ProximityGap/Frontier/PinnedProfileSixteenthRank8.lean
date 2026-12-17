/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank7

/-! Kernel values of local-rank upper-bound slices 41 through 51.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank8
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_41 : row 41 = 157092909 := by decide +kernel
private theorem row_42 : row 42 = 153611073 := by decide +kernel
private theorem row_43 : row 43 = 150189586 := by decide +kernel
private theorem row_44 : row 44 = 146805840 := by decide +kernel
private theorem row_45 : row 45 = 143476374 := by decide +kernel
private theorem row_46 : row 46 = 140178652 := by decide +kernel
private theorem row_47 : row 47 = 136929753 := by decide +kernel
private theorem row_48 : row 48 = 133707195 := by decide +kernel
private theorem row_49 : row 49 = 130528615 := by decide +kernel
private theorem row_50 : row 50 = 127371567 := by decide +kernel
private theorem row_51 : row 51 = 124254264 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (41 + a)) 11 = 1544145828 := by
  norm_num only [sumTo, row_41, row_42, row_43, row_44, row_45, row_46, row_47, row_48,
    row_49, row_50, row_51]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank8
