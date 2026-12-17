/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileHalfRank1

/-! Kernel values of local-rank upper-bound slices 37 through 64.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileHalfRank2
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 330 (443 + 1 - a - j - i) (TriangularThree.allowance 194 i j a))
    (194 + 1 - 3 * a - 2 * j)) ((194 - 3 * a) / 2 + 1)

private theorem row_37 : row 37 = 72430445 := by decide +kernel
private theorem row_38 : row 38 = 68179787 := by decide +kernel
private theorem row_39 : row 39 = 63987244 := by decide +kernel
private theorem row_40 : row 40 = 59900370 := by decide +kernel
private theorem row_41 : row 41 = 55879746 := by decide +kernel
private theorem row_42 : row 42 = 51973983 := by decide +kernel
private theorem row_43 : row 43 = 48143183 := by decide +kernel
private theorem row_44 : row 44 = 44437036 := by decide +kernel
private theorem row_45 : row 45 = 40815155 := by decide +kernel
private theorem row_46 : row 46 = 37328331 := by decide +kernel
private theorem row_47 : row 47 = 33935670 := by decide +kernel
private theorem row_48 : row 48 = 30689082 := by decide +kernel
private theorem row_49 : row 49 = 27547148 := by decide +kernel
private theorem row_50 : row 50 = 24562915 := by decide +kernel
private theorem row_51 : row 51 = 21694421 := by decide +kernel
private theorem row_52 : row 52 = 18995868 := by decide +kernel
private theorem row_53 : row 53 = 16424733 := by decide +kernel
private theorem row_54 : row 54 = 14036391 := by decide +kernel
private theorem row_55 : row 55 = 11787740 := by decide +kernel
private theorem row_56 : row 56 = 9735346 := by decide +kernel
private theorem row_57 : row 57 = 7835510 := by decide +kernel
private theorem row_58 : row 58 = 6146007 := by decide +kernel
private theorem row_59 : row 59 = 4622523 := by decide +kernel
private theorem row_60 : row 60 = 3324060 := by decide +kernel
private theorem row_61 : row 61 = 2205671 := by decide +kernel
private theorem row_62 : row 62 = 1327603 := by decide +kernel
private theorem row_63 : row 63 = 644258 := by decide +kernel
private theorem row_64 : row 64 = 217146 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (37 + a)) 28 = 778807372 := by
  norm_num only [sumTo, row_37, row_38, row_39, row_40, row_41, row_42, row_43, row_44,
    row_45, row_46, row_47, row_48, row_49, row_50, row_51, row_52, row_53, row_54, row_55,
    row_56, row_57, row_58, row_59, row_60, row_61, row_62, row_63, row_64]

#print axioms block
end ProximityGap.PinnedProfileHalfRank2
