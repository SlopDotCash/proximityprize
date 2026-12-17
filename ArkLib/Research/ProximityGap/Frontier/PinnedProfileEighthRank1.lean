/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank0

/-! Kernel values of local-rank upper-bound slices 5 through 9.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_5 : row 5 = 298214064 := by decide +kernel
private theorem row_6 : row 6 = 292910742 := by decide +kernel
private theorem row_7 : row 7 = 287645010 := by decide +kernel
private theorem row_8 : row 8 = 282438156 := by decide +kernel
private theorem row_9 : row 9 = 277269789 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (5 + a)) 5 = 1438477761 := by
  norm_num only [sumTo, row_5, row_6, row_7, row_8, row_9]

#print axioms block
end ProximityGap.PinnedProfileEighthRank1
