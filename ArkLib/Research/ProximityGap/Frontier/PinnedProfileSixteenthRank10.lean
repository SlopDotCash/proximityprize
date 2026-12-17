/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileSixteenthRank9

/-! Kernel values of local-rank upper-bound slices 72 through 107.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileSixteenthRank10
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 267 (834 + 1 - a - j - i) (TriangularThree.allowance 321 i j a))
    (321 + 1 - 3 * a - 2 * j)) ((321 - 3 * a) / 2 + 1)

private theorem row_72 : row 72 = 63366813 := by decide +kernel
private theorem row_73 : row 73 = 60671701 := by decide +kernel
private theorem row_74 : row 74 = 57986745 := by decide +kernel
private theorem row_75 : row 75 = 55338474 := by decide +kernel
private theorem row_76 : row 76 = 52703272 := by decide +kernel
private theorem row_77 : row 77 = 50108478 := by decide +kernel
private theorem row_78 : row 78 = 47530260 := by decide +kernel
private theorem row_79 : row 79 = 44996785 := by decide +kernel
private theorem row_80 : row 80 = 42483987 := by decide +kernel
private theorem row_81 : row 81 = 40020879 := by decide +kernel
private theorem row_82 : row 82 = 37583143 := by decide +kernel
private theorem row_83 : row 83 = 35200656 := by decide +kernel
private theorem row_84 : row 84 = 32848830 := by decide +kernel
private theorem row_85 : row 85 = 30558424 := by decide +kernel
private theorem row_86 : row 86 = 28304562 := by decide +kernel
private theorem row_87 : row 87 = 26118903 := by decide +kernel
private theorem row_88 : row 88 = 23976265 := by decide +kernel
private theorem row_89 : row 89 = 21909225 := by decide +kernel
private theorem row_90 : row 90 = 19892277 := by decide +kernel
private theorem row_91 : row 91 = 17958934 := by decide +kernel
private theorem row_92 : row 92 = 16083348 := by decide +kernel
private theorem row_93 : row 93 = 14299986 := by decide +kernel
private theorem row_94 : row 94 = 12582640 := by decide +kernel
private theorem row_95 : row 95 = 10966749 := by decide +kernel
private theorem row_96 : row 96 = 9425727 := by decide +kernel
private theorem row_97 : row 97 = 7996003 := by decide +kernel
private theorem row_98 : row 98 = 6650595 := by decide +kernel
private theorem row_99 : row 99 = 5426940 := by decide +kernel
private theorem row_100 : row 100 = 4297642 := by decide +kernel
private theorem row_101 : row 101 = 3301164 := by decide +kernel
private theorem row_102 : row 102 = 2409678 := by decide +kernel
private theorem row_103 : row 103 = 1662691 := by decide +kernel
private theorem row_104 : row 104 = 1031925 := by decide +kernel
private theorem row_105 : row 105 = 557949 := by decide +kernel
private theorem row_106 : row 106 = 212017 := by decide +kernel
private theorem row_107 : row 107 = 35778 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (72 + a)) 36 = 886499445 := by
  norm_num only [sumTo, row_72, row_73, row_74, row_75, row_76, row_77, row_78, row_79,
    row_80, row_81, row_82, row_83, row_84, row_85, row_86, row_87, row_88, row_89, row_90,
    row_91, row_92, row_93, row_94, row_95, row_96, row_97, row_98, row_99, row_100, row_101,
    row_102, row_103, row_104, row_105, row_106, row_107]

#print axioms block
end ProximityGap.PinnedProfileSixteenthRank10
