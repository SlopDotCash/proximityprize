/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileQuarterRank3

/-! Kernel values of local-rank upper-bound slices 40 through 82.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileQuarterRank4
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 307 (546 + 1 - a - j - i) (TriangularThree.allowance 248 i j a))
    (248 + 1 - 3 * a - 2 * j)) ((248 - 3 * a) / 2 + 1)

private theorem row_40 : row 40 = 120129936 := by decide +kernel
private theorem row_41 : row 41 = 115961286 := by decide +kernel
private theorem row_42 : row 42 = 111834880 := by decide +kernel
private theorem row_43 : row 43 = 107719770 := by decide +kernel
private theorem row_44 : row 44 = 103650015 := by decide +kernel
private theorem row_45 : row 45 = 99594409 := by decide +kernel
private theorem row_46 : row 46 = 95587881 := by decide +kernel
private theorem row_47 : row 47 = 91598949 := by decide +kernel
private theorem row_48 : row 48 = 87663430 := by decide +kernel
private theorem row_49 : row 49 = 83749548 := by decide +kernel
private theorem row_50 : row 50 = 79894026 := by decide +kernel
private theorem row_51 : row 51 = 76064776 := by decide +kernel
private theorem row_52 : row 52 = 72299445 := by decide +kernel
private theorem row_53 : row 53 = 68565615 := by decide +kernel
private theorem row_54 : row 54 = 64901875 := by decide +kernel
private theorem row_55 : row 55 = 61275459 := by decide +kernel
private theorem row_56 : row 56 = 57725916 := by decide +kernel
private theorem row_57 : row 57 = 54220114 := by decide +kernel
private theorem row_58 : row 58 = 50798580 := by decide +kernel
private theorem row_59 : row 59 = 47427798 := by decide +kernel
private theorem row_60 : row 60 = 44149291 := by decide +kernel
private theorem row_61 : row 61 = 40929141 := by decide +kernel
private theorem row_62 : row 62 = 37809885 := by decide +kernel
private theorem row_63 : row 63 = 34757185 := by decide +kernel
private theorem row_64 : row 64 = 31814610 := by decide +kernel
private theorem row_65 : row 65 = 28947384 := by decide +kernel
private theorem row_66 : row 66 = 26200126 := by decide +kernel
private theorem row_67 : row 67 = 23537604 := by decide +kernel
private theorem row_68 : row 68 = 21005505 := by decide +kernel
private theorem row_69 : row 69 = 18568123 := by decide +kernel
private theorem row_70 : row 70 = 16272231 := by decide +kernel
private theorem row_71 : row 71 = 14081631 := by decide +kernel
private theorem row_72 : row 72 = 12044200 := by decide +kernel
private theorem row_73 : row 73 = 10123230 := by decide +kernel
private theorem row_74 : row 74 = 8367720 := by decide +kernel
private theorem row_75 : row 75 = 6740434 := by decide +kernel
private theorem row_76 : row 76 = 5291511 := by decide +kernel
private theorem row_77 : row 77 = 3983169 := by decide +kernel
private theorem row_78 : row 78 = 2866705 := by decide +kernel
private theorem row_79 : row 79 = 1903773 := by decide +kernel
private theorem row_80 : row 80 = 1146846 := by decide +kernel
private theorem row_81 : row 81 = 556996 := by decide +kernel
private theorem row_82 : row 82 = 187890 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (40 + a)) 43 = 2041948898 := by
  norm_num only [sumTo, row_40, row_41, row_42, row_43, row_44, row_45, row_46, row_47,
    row_48, row_49, row_50, row_51, row_52, row_53, row_54, row_55, row_56, row_57, row_58,
    row_59, row_60, row_61, row_62, row_63, row_64, row_65, row_66, row_67, row_68, row_69,
    row_70, row_71, row_72, row_73, row_74, row_75, row_76, row_77, row_78, row_79, row_80,
    row_81, row_82]

#print axioms block
end ProximityGap.PinnedProfileQuarterRank4
