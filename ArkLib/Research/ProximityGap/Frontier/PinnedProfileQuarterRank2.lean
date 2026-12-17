/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileQuarterRank1

/-! Kernel values of local-rank upper-bound slices 14 through 23.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileQuarterRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 307 (546 + 1 - a - j - i) (TriangularThree.allowance 248 i j a))
    (248 + 1 - 3 * a - 2 * j)) ((248 - 3 * a) / 2 + 1)

private theorem row_14 : row 14 = 236677185 := by decide +kernel
private theorem row_15 : row 15 = 231806509 := by decide +kernel
private theorem row_16 : row 16 = 226993326 := by decide +kernel
private theorem row_17 : row 17 = 222208404 := by decide +kernel
private theorem row_18 : row 18 = 217476130 := by decide +kernel
private theorem row_19 : row 19 = 212767248 := by decide +kernel
private theorem row_20 : row 20 = 208106781 := by decide +kernel
private theorem row_21 : row 21 = 203465431 := by decide +kernel
private theorem row_22 : row 22 = 198868875 := by decide +kernel
private theorem row_23 : row 23 = 194287755 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (14 + a)) 10 = 2152657644 := by
  norm_num only [sumTo, row_14, row_15, row_16, row_17, row_18, row_19, row_20, row_21,
    row_22, row_23]

#print axioms block
end ProximityGap.PinnedProfileQuarterRank2
