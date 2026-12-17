/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of local-rank upper-bound slices 0 through 11.
The block values are summed by the profile theorem. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileHalfRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 330 (443 + 1 - a - j - i) (TriangularThree.allowance 194 i j a))
    (194 + 1 - 3 * a - 2 * j)) ((194 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 261320050 := by decide +kernel
private theorem row_1 : row 1 = 255701576 := by decide +kernel
private theorem row_2 : row 2 = 250127363 := by decide +kernel
private theorem row_3 : row 3 = 244563673 := by decide +kernel
private theorem row_4 : row 4 = 239042112 := by decide +kernel
private theorem row_5 : row 5 = 233528805 := by decide +kernel
private theorem row_6 : row 6 = 228056091 := by decide +kernel
private theorem row_7 : row 7 = 222589940 := by decide +kernel
private theorem row_8 : row 8 = 217163442 := by decide +kernel
private theorem row_9 : row 9 = 211742394 := by decide +kernel
private theorem row_10 : row 10 = 206360655 := by decide +kernel
private theorem row_11 : row 11 = 200983831 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (0 + a)) 12 = 2771179932 := by
  norm_num only [sumTo, row_0, row_1, row_2, row_3, row_4, row_5, row_6, row_7, row_8, row_9,
    row_10, row_11]

#print axioms block
end ProximityGap.PinnedProfileHalfRank0
