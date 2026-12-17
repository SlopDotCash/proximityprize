/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank4

/-! Kernel values of local-rank upper-bound slices 32 through 44.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_32 : row 32 = 173539857 := by decide +kernel
private theorem row_33 : row 33 = 169645981 := by decide +kernel
private theorem row_34 : row 34 = 165798936 := by decide +kernel
private theorem row_35 : row 35 = 161973165 := by decide +kernel
private theorem row_36 : row 36 = 158190145 := by decide +kernel
private theorem row_37 : row 37 = 154424304 := by decide +kernel
private theorem row_38 : row 38 = 150697746 := by decide +kernel
private theorem row_39 : row 39 = 146984866 := by decide +kernel
private theorem row_40 : row 40 = 143308413 := by decide +kernel
private theorem row_41 : row 41 = 139642731 := by decide +kernel
private theorem row_42 : row 42 = 136011232 := by decide +kernel
private theorem row_43 : row 43 = 132388191 := by decide +kernel
private theorem row_44 : row 44 = 128797701 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (32 + a)) 13 = 1961403268 := by
  norm_num only [sumTo, row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39,
    row_40, row_41, row_42, row_43, row_44]

#print axioms block
end ProximityGap.PinnedProfileEighthRank5
