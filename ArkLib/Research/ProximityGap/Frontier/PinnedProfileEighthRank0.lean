/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TriangularThreeRank

/-! Kernel values of local-rank upper-bound slices 0 through 4.
The block values are summed by the profile theorem. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank0
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_0 : row 0 = 325471032 := by decide +kernel
private theorem row_1 : row 1 = 319921683 := by decide +kernel
private theorem row_2 : row 2 = 314429448 := by decide +kernel
private theorem row_3 : row 3 = 308973711 := by decide +kernel
private theorem row_4 : row 4 = 303575424 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (0 + a)) 5 = 1572371298 := by
  norm_num only [sumTo, row_0, row_1, row_2, row_3, row_4]

#print axioms block
end ProximityGap.PinnedProfileEighthRank0
