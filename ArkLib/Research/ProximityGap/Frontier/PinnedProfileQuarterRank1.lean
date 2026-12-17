/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileQuarterRank0

/-! Kernel values of local-rank upper-bound slices 6 through 13.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileQuarterRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 307 (546 + 1 - a - j - i) (TriangularThree.allowance 248 i j a))
    (248 + 1 - 3 * a - 2 * j)) ((248 - 3 * a) / 2 + 1)

private theorem row_6 : row 6 = 277539991 := by decide +kernel
private theorem row_7 : row 7 = 272205039 := by decide +kernel
private theorem row_8 : row 8 = 266953080 := by decide +kernel
private theorem row_9 : row 9 = 261754798 := by decide +kernel
private theorem row_10 : row 10 = 256632216 := by decide +kernel
private theorem row_11 : row 11 = 251556066 := by decide +kernel
private theorem row_12 : row 12 = 246548935 := by decide +kernel
private theorem row_13 : row 13 = 241581585 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (6 + a)) 8 = 2074771710 := by
  norm_num only [sumTo, row_6, row_7, row_8, row_9, row_10, row_11, row_12, row_13]

#print axioms block
end ProximityGap.PinnedProfileQuarterRank1
