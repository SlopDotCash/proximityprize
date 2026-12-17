/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileQuarterRank2

/-! Kernel values of local-rank upper-bound slices 24 through 39.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileQuarterRank3
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 307 (546 + 1 - a - j - i) (TriangularThree.allowance 248 i j a))
    (248 + 1 - 3 * a - 2 * j)) ((248 - 3 * a) / 2 + 1)

private theorem row_24 : row 24 = 189748420 := by decide +kernel
private theorem row_25 : row 25 = 185221434 := by decide +kernel
private theorem row_26 : row 26 = 180733836 := by decide +kernel
private theorem row_27 : row 27 = 176256094 := by decide +kernel
private theorem row_28 : row 28 = 171815955 := by decide +kernel
private theorem row_29 : row 29 = 167383773 := by decide +kernel
private theorem row_30 : row 30 = 162988021 := by decide +kernel
private theorem row_31 : row 31 = 158598921 := by decide +kernel
private theorem row_32 : row 32 = 154245690 := by decide +kernel
private theorem row_33 : row 33 = 149898400 := by decide +kernel
private theorem row_34 : row 34 = 145587030 := by decide +kernel
private theorem row_35 : row 35 = 141281484 := by decide +kernel
private theorem row_36 : row 36 = 137012521 := by decide +kernel
private theorem row_37 : row 37 = 132749859 := by decide +kernel
private theorem row_38 : row 38 = 128525055 := by decide +kernel
private theorem row_39 : row 39 = 124307623 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (24 + a)) 16 = 2506354116 := by
  norm_num only [sumTo, row_24, row_25, row_26, row_27, row_28, row_29, row_30, row_31,
    row_32, row_33, row_34, row_35, row_36, row_37, row_38, row_39]

#print axioms block
end ProximityGap.PinnedProfileQuarterRank3
