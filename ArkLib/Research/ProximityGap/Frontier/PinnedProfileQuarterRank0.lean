/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of local-rank upper-bound slices 0 through 5.
The block values are summed by the profile theorem. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileQuarterRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 307 (546 + 1 - a - j - i) (TriangularThree.allowance 248 i j a))
    (248 + 1 - 3 * a - 2 * j)) ((248 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 311004443 := by decide +kernel
private theorem row_1 : row 1 = 305249733 := by decide +kernel
private theorem row_2 : row 2 = 299574083 := by decide +kernel
private theorem row_3 : row 3 = 293953916 := by decide +kernel
private theorem row_4 : row 4 = 288415567 := by decide +kernel
private theorem row_5 : row 5 = 282935373 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (0 + a)) 6 = 1781133115 := by
  norm_num only [sumTo, row_0, row_1, row_2, row_3, row_4, row_5]

#print axioms block
end ProximityGap.PinnedProfileQuarterRank0
