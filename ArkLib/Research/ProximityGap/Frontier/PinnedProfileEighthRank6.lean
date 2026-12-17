/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.PinnedProfileEighthRank5

/-! Kernel values of local-rank upper-bound slices 45 through 94.
The preceding block is imported to bound peak memory in parallel builds. -/
set_option autoImplicit false
namespace ProximityGap.PinnedProfileEighthRank6
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

def row (a : ℕ) : ℕ :=
  sumTo (fun j => sumTo (fun i =>
    TriangularThree.slice 286 (674 + 1 - a - j - i) (TriangularThree.allowance 284 i j a))
    (284 + 1 - 3 * a - 2 * j)) ((284 - 3 * a) / 2 + 1)

private theorem row_45 : row 45 = 125213950 := by decide +kernel
private theorem row_46 : row 46 = 121661730 := by decide +kernel
private theorem row_47 : row 47 = 118115124 := by decide +kernel
private theorem row_48 : row 48 = 114599641 := by decide +kernel
private theorem row_49 : row 49 = 111089241 := by decide +kernel
private theorem row_50 : row 50 = 107610168 := by decide +kernel
private theorem row_51 : row 51 = 104136241 := by decide +kernel
private theorem row_52 : row 52 = 100694457 := by decide +kernel
private theorem row_53 : row 53 = 97258476 := by decide +kernel
private theorem row_54 : row 54 = 93856066 := by decide +kernel
private theorem row_55 : row 55 = 90460710 := by decide +kernel
private theorem row_56 : row 56 = 87100965 := by decide +kernel
private theorem row_57 : row 57 = 83750119 := by decide +kernel
private theorem row_58 : row 58 = 80437536 := by decide +kernel
private theorem row_59 : row 59 = 77136291 := by decide +kernel
private theorem row_60 : row 60 = 73876573 := by decide +kernel
private theorem row_61 : row 61 = 70631226 := by decide +kernel
private theorem row_62 : row 62 = 67431282 := by decide +kernel
private theorem row_63 : row 63 = 64249336 := by decide +kernel
private theorem row_64 : row 64 = 61117281 := by decide +kernel
private theorem row_65 : row 65 = 58007445 := by decide +kernel
private theorem row_66 : row 66 = 54952600 := by decide +kernel
private theorem row_67 : row 67 = 51924789 := by decide +kernel
private theorem row_68 : row 68 = 48957681 := by decide +kernel
private theorem row_69 : row 69 = 46023016 := by decide +kernel
private theorem row_70 : row 70 = 43155378 := by decide +kernel
private theorem row_71 : row 71 = 40326186 := by decide +kernel
private theorem row_72 : row 72 = 37570957 := by decide +kernel
private theorem row_73 : row 73 = 34860771 := by decide +kernel
private theorem row_74 : row 74 = 32232096 := by decide +kernel
private theorem row_75 : row 75 = 29655655 := by decide +kernel
private theorem row_76 : row 76 = 27168885 := by decide +kernel
private theorem row_77 : row 77 = 24742134 := by decide +kernel
private theorem row_78 : row 78 = 22413826 := by decide +kernel
private theorem row_79 : row 79 = 20153916 := by decide +kernel
private theorem row_80 : row 80 = 18001833 := by decide +kernel
private theorem row_81 : row 81 = 15927121 := by decide +kernel
private theorem row_82 : row 82 = 13970232 := by decide +kernel
private theorem row_83 : row 83 = 12100281 := by decide +kernel
private theorem row_84 : row 84 = 10358761 := by decide +kernel
private theorem row_85 : row 85 = 8714340 := by decide +kernel
private theorem row_86 : row 86 = 7209570 := by decide +kernel
private theorem row_87 : row 87 = 5812654 := by decide +kernel
private theorem row_88 : row 88 = 4567221 := by decide +kernel
private theorem row_89 : row 89 = 3440991 := by decide +kernel
private theorem row_90 : row 90 = 2478688 := by decide +kernel
private theorem row_91 : row 91 = 1647531 := by decide +kernel
private theorem row_92 : row 92 = 993357 := by decide +kernel
private theorem row_93 : row 93 = 482866 := by decide +kernel
private theorem row_94 : row 94 = 163026 := by decide +kernel

/-- Exact sum of this block of highest-exponent slices. -/
theorem block : sumTo (fun a => row (45 + a)) 50 = 2528440220 := by
  norm_num only [sumTo, row_45, row_46, row_47, row_48, row_49, row_50, row_51, row_52,
    row_53, row_54, row_55, row_56, row_57, row_58, row_59, row_60, row_61, row_62, row_63,
    row_64, row_65, row_66, row_67, row_68, row_69, row_70, row_71, row_72, row_73, row_74,
    row_75, row_76, row_77, row_78, row_79, row_80, row_81, row_82, row_83, row_84, row_85,
    row_86, row_87, row_88, row_89, row_90, row_91, row_92, row_93, row_94]

#print axioms block
end ProximityGap.PinnedProfileEighthRank6
