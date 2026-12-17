/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank2

/-! Kernel values of local-rank upper-bound slices 16 through 22.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_16 : row 16 = 242557872 := by decide +kernel
private theorem row_17 : row 17 = 237806055 := by decide +kernel
private theorem row_18 : row 18 = 233121096 := by decide +kernel
private theorem row_19 : row 19 = 228482619 := by decide +kernel
private theorem row_20 : row 20 = 223913352 := by decide +kernel
private theorem row_21 : row 21 = 219392868 := by decide +kernel
private theorem row_22 : row 22 = 214944198 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (16 + a)) 7 = 1600218060 := by
  norm_num only [sumTo, row_16, row_17, row_18, row_19, row_20, row_21, row_22]

#print axioms block
end ProximityGap.PinnedProfileEighthRank3
