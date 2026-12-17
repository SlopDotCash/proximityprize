/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileHalfRank0

/-! Kernel values of local-rank upper-bound slices 12 through 36.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileHalfRank1
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 330 (443 + 1 - a - j - i) (TriangularThree.allowance 194 i j a))
    (194 + 1 - 3 * a - 2 * j)) ((194 - 3 * a) / 2 + 1)

private theorem row_12 : row 12 = 195646568 := by decide +kernel
private theorem row_13 : row 13 = 190314263 := by decide +kernel
private theorem row_14 : row 14 = 185022367 := by decide +kernel
private theorem row_15 : row 15 = 179736050 := by decide +kernel
private theorem row_16 : row 16 = 174491586 := by decide +kernel
private theorem row_17 : row 17 = 169253900 := by decide +kernel
private theorem row_18 : row 18 = 164060107 := by decide +kernel
private theorem row_19 : row 19 = 158874869 := by decide +kernel
private theorem row_20 : row 20 = 153736160 := by decide +kernel
private theorem row_21 : row 21 = 148608361 := by decide +kernel
private theorem row_22 : row 22 = 143530323 := by decide +kernel
private theorem row_23 : row 23 = 138466128 := by decide +kernel
private theorem row_24 : row 24 = 133455522 := by decide +kernel
private theorem row_25 : row 25 = 128462270 := by decide +kernel
private theorem row_26 : row 26 = 123527031 := by decide +kernel
private theorem row_27 : row 27 = 118613235 := by decide +kernel
private theorem row_28 : row 28 = 113762472 := by decide +kernel
private theorem row_29 : row 29 = 108937819 := by decide +kernel
private theorem row_30 : row 30 = 104181815 := by decide +kernel
private theorem row_31 : row 31 = 99457166 := by decide +kernel
private theorem row_32 : row 32 = 94807378 := by decide +kernel
private theorem row_33 : row 33 = 90194768 := by decide +kernel
private theorem row_34 : row 34 = 85663827 := by decide +kernel
private theorem row_35 : row 35 = 81176465 := by decide +kernel
private theorem row_36 : row 36 = 76778176 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (12 + a)) 25 = 3360758626 := by
  norm_num only [sumTo, row_12, row_13, row_14, row_15, row_16, row_17, row_18, row_19,
    row_20, row_21, row_22, row_23, row_24, row_25, row_26, row_27, row_28, row_29, row_30,
    row_31, row_32, row_33, row_34, row_35, row_36]

#print axioms block
end ProximityGap.PinnedProfileHalfRank1
