/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank4

/-! Kernel values of local-rank upper-bound slices 20 through 25.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank5
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_20 : row 20 = 241498027 := by decide +kernel
private theorem row_21 : row 21 = 237042473 := by decide +kernel
private theorem row_22 : row 22 = 232618843 := by decide +kernel
private theorem row_23 : row 23 = 228245468 := by decide +kernel
private theorem row_24 : row 24 = 223904485 := by decide +kernel
private theorem row_25 : row 25 = 219614387 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (20 + a)) 6 = 1382923683 := by
  norm_num only [sumTo, row_20, row_21, row_22, row_23, row_24, row_25]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank5
