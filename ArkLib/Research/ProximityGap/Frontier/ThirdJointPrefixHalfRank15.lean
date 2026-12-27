/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 81..117 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank15
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_81_0 : block 598 353 152 775 81 0 16 = 206393001 := by decide +kernel
private theorem b_81_1 : block 598 353 152 775 81 16 32 = 148362151 := by decide +kernel
private theorem b_81_2 : block 598 353 152 775 81 32 48 = 82018297 := by decide +kernel
private theorem b_81_3 : block 598 353 152 775 81 48 56 = 11115943 := by decide +kernel
private theorem row_81 : row 598 353 152 775 81 = 447889392 := by
  rw [row_eq_block 598 353 152 775 81]
  have h0 : block 598 353 152 775 81 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 81 0 16 = 206393001 := advance (by decide) h0 b_81_0
  have h2 : block 598 353 152 775 81 0 32 = 354755152 := advance (by decide) h1 b_81_1
  have h3 : block 598 353 152 775 81 0 48 = 436773449 := advance (by decide) h2 b_81_2
  have h4 : block 598 353 152 775 81 0 56 = 447889392 := advance (by decide) h3 b_81_3
  exact h4
private theorem b_82_0 : block 598 353 152 775 82 0 16 = 201710683 := by decide +kernel
private theorem b_82_1 : block 598 353 152 775 82 16 32 = 142755059 := by decide +kernel
private theorem b_82_2 : block 598 353 152 775 82 32 48 = 75025625 := by decide +kernel
private theorem b_82_3 : block 598 353 152 775 82 48 54 = 7344316 := by decide +kernel
private theorem row_82 : row 598 353 152 775 82 = 426835683 := by
  rw [row_eq_block 598 353 152 775 82]
  have h0 : block 598 353 152 775 82 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 82 0 16 = 201710683 := advance (by decide) h0 b_82_0
  have h2 : block 598 353 152 775 82 0 32 = 344465742 := advance (by decide) h1 b_82_1
  have h3 : block 598 353 152 775 82 0 48 = 419491367 := advance (by decide) h2 b_82_2
  have h4 : block 598 353 152 775 82 0 54 = 426835683 := advance (by decide) h3 b_82_3
  exact h4
private theorem b_83_0 : block 598 353 152 775 83 0 16 = 196927965 := by decide +kernel
private theorem b_83_1 : block 598 353 152 775 83 16 32 = 137027566 := by decide +kernel
private theorem b_83_2 : block 598 353 152 775 83 32 48 = 67870969 := by decide +kernel
private theorem b_83_3 : block 598 353 152 775 83 48 53 = 4400461 := by decide +kernel
private theorem row_83 : row 598 353 152 775 83 = 406226961 := by
  rw [row_eq_block 598 353 152 775 83]
  have h0 : block 598 353 152 775 83 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 83 0 16 = 196927965 := advance (by decide) h0 b_83_0
  have h2 : block 598 353 152 775 83 0 32 = 333955531 := advance (by decide) h1 b_83_1
  have h3 : block 598 353 152 775 83 0 48 = 401826500 := advance (by decide) h2 b_83_2
  have h4 : block 598 353 152 775 83 0 53 = 406226961 := advance (by decide) h3 b_83_3
  exact h4
private theorem b_84_0 : block 598 353 152 775 84 0 16 = 192043531 := by decide +kernel
private theorem b_84_1 : block 598 353 152 775 84 16 32 = 131182162 := by decide +kernel
private theorem b_84_2 : block 598 353 152 775 84 32 48 = 60569753 := by decide +kernel
private theorem b_84_3 : block 598 353 152 775 84 48 51 = 2126616 := by decide +kernel
private theorem row_84 : row 598 353 152 775 84 = 385922062 := by
  rw [row_eq_block 598 353 152 775 84]
  have h0 : block 598 353 152 775 84 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 84 0 16 = 192043531 := advance (by decide) h0 b_84_0
  have h2 : block 598 353 152 775 84 0 32 = 323225693 := advance (by decide) h1 b_84_1
  have h3 : block 598 353 152 775 84 0 48 = 383795446 := advance (by decide) h2 b_84_2
  have h4 : block 598 353 152 775 84 0 51 = 385922062 := advance (by decide) h3 b_84_3
  exact h4
private theorem b_85_0 : block 598 353 152 775 85 0 16 = 187056061 := by decide +kernel
private theorem b_85_1 : block 598 353 152 775 85 16 32 = 125210177 := by decide +kernel
private theorem b_85_2 : block 598 353 152 775 85 32 48 = 53102329 := by decide +kernel
private theorem b_85_3 : block 598 353 152 775 85 48 50 = 713423 := by decide +kernel
private theorem row_85 : row 598 353 152 775 85 = 366081990 := by
  rw [row_eq_block 598 353 152 775 85]
  have h0 : block 598 353 152 775 85 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 85 0 16 = 187056061 := advance (by decide) h0 b_85_0
  have h2 : block 598 353 152 775 85 0 32 = 312266238 := advance (by decide) h1 b_85_1
  have h3 : block 598 353 152 775 85 0 48 = 365368567 := advance (by decide) h2 b_85_2
  have h4 : block 598 353 152 775 85 0 50 = 366081990 := advance (by decide) h3 b_85_3
  exact h4
private theorem b_86_0 : block 598 353 152 775 86 0 16 = 181964231 := by decide +kernel
private theorem b_86_1 : block 598 353 152 775 86 16 32 = 119115652 := by decide +kernel
private theorem b_86_2 : block 598 353 152 775 86 32 48 = 45484505 := by decide +kernel
private theorem row_86 : row 598 353 152 775 86 = 346564388 := by
  rw [row_eq_block 598 353 152 775 86]
  have h0 : block 598 353 152 775 86 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 86 0 16 = 181964231 := advance (by decide) h0 b_86_0
  have h2 : block 598 353 152 775 86 0 32 = 301079883 := advance (by decide) h1 b_86_1
  have h3 : block 598 353 152 775 86 0 48 = 346564388 := advance (by decide) h2 b_86_2
  exact h3
private theorem b_87_0 : block 598 353 152 775 87 0 16 = 176766713 := by decide +kernel
private theorem b_87_1 : block 598 353 152 775 87 16 32 = 112888186 := by decide +kernel
private theorem b_87_2 : block 598 353 152 775 87 32 47 = 37877150 := by decide +kernel
private theorem row_87 : row 598 353 152 775 87 = 327532049 := by
  rw [row_eq_block 598 353 152 775 87]
  have h0 : block 598 353 152 775 87 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 87 0 16 = 176766713 := advance (by decide) h0 b_87_0
  have h2 : block 598 353 152 775 87 0 32 = 289654899 := advance (by decide) h1 b_87_1
  have h3 : block 598 353 152 775 87 0 47 = 327532049 := advance (by decide) h2 b_87_2
  exact h3
private theorem b_88_0 : block 598 353 152 775 88 0 16 = 171462175 := by decide +kernel
private theorem b_88_1 : block 598 353 152 775 88 16 32 = 106533425 := by decide +kernel
private theorem b_88_2 : block 598 353 152 775 88 32 45 = 30845805 := by decide +kernel
private theorem row_88 : row 598 353 152 775 88 = 308841405 := by
  rw [row_eq_block 598 353 152 775 88]
  have h0 : block 598 353 152 775 88 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 88 0 16 = 171462175 := advance (by decide) h0 b_88_0
  have h2 : block 598 353 152 775 88 0 32 = 277995600 := advance (by decide) h1 b_88_1
  have h3 : block 598 353 152 775 88 0 45 = 308841405 := advance (by decide) h2 b_88_2
  exact h3
private theorem b_89_0 : block 598 353 152 775 89 0 16 = 166049281 := by decide +kernel
private theorem b_89_1 : block 598 353 152 775 89 16 32 = 100039183 := by decide +kernel
private theorem b_89_2 : block 598 353 152 775 89 32 44 = 24568592 := by decide +kernel
private theorem row_89 : row 598 353 152 775 89 = 290657056 := by
  rw [row_eq_block 598 353 152 775 89]
  have h0 : block 598 353 152 775 89 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 89 0 16 = 166049281 := advance (by decide) h0 b_89_0
  have h2 : block 598 353 152 775 89 0 32 = 266088464 := advance (by decide) h1 b_89_1
  have h3 : block 598 353 152 775 89 0 44 = 290657056 := advance (by decide) h2 b_89_2
  exact h3
private theorem b_90_0 : block 598 353 152 775 90 0 16 = 160526691 := by decide +kernel
private theorem b_90_1 : block 598 353 152 775 90 16 32 = 93412765 := by decide +kernel
private theorem b_90_2 : block 598 353 152 775 90 32 42 = 18894749 := by decide +kernel
private theorem row_90 : row 598 353 152 775 90 = 272834205 := by
  rw [row_eq_block 598 353 152 775 90]
  have h0 : block 598 353 152 775 90 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 90 0 16 = 160526691 := advance (by decide) h0 b_90_0
  have h2 : block 598 353 152 775 90 0 32 = 253939456 := advance (by decide) h1 b_90_1
  have h3 : block 598 353 152 775 90 0 42 = 272834205 := advance (by decide) h2 b_90_2
  exact h3
private theorem b_91_0 : block 598 353 152 775 91 0 16 = 154893061 := by decide +kernel
private theorem b_91_1 : block 598 353 152 775 91 16 32 = 86640146 := by decide +kernel
private theorem b_91_2 : block 598 353 152 775 91 32 41 = 14006070 := by decide +kernel
private theorem row_91 : row 598 353 152 775 91 = 255539277 := by
  rw [row_eq_block 598 353 152 775 91]
  have h0 : block 598 353 152 775 91 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 91 0 16 = 154893061 := advance (by decide) h0 b_91_0
  have h2 : block 598 353 152 775 91 0 32 = 241533207 := advance (by decide) h1 b_91_1
  have h3 : block 598 353 152 775 91 0 41 = 255539277 := advance (by decide) h2 b_91_2
  exact h3
private theorem b_92_0 : block 598 353 152 775 92 0 16 = 149147047 := by decide +kernel
private theorem b_92_1 : block 598 353 152 775 92 16 32 = 79730344 := by decide +kernel
private theorem b_92_2 : block 598 353 152 775 92 32 39 = 9748841 := by decide +kernel
private theorem row_92 : row 598 353 152 775 92 = 238626232 := by
  rw [row_eq_block 598 353 152 775 92]
  have h0 : block 598 353 152 775 92 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 92 0 16 = 149147047 := advance (by decide) h0 b_92_0
  have h2 : block 598 353 152 775 92 0 32 = 228877391 := advance (by decide) h1 b_92_1
  have h3 : block 598 353 152 775 92 0 39 = 238626232 := advance (by decide) h2 b_92_2
  exact h3
private theorem b_93_0 : block 598 353 152 775 93 0 16 = 143287305 := by decide +kernel
private theorem b_93_1 : block 598 353 152 775 93 16 32 = 72667441 := by decide +kernel
private theorem b_93_2 : block 598 353 152 775 93 32 38 = 6308600 := by decide +kernel
private theorem row_93 : row 598 353 152 775 93 = 222263346 := by
  rw [row_eq_block 598 353 152 775 93]
  have h0 : block 598 353 152 775 93 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 93 0 16 = 143287305 := advance (by decide) h0 b_93_0
  have h2 : block 598 353 152 775 93 0 32 = 215954746 := advance (by decide) h1 b_93_1
  have h3 : block 598 353 152 775 93 0 38 = 222263346 := advance (by decide) h2 b_93_2
  exact h3
private theorem b_94_0 : block 598 353 152 775 94 0 16 = 137312491 := by decide +kernel
private theorem b_94_1 : block 598 353 152 775 94 16 32 = 65462222 := by decide +kernel
private theorem b_94_2 : block 598 353 152 775 94 32 36 = 3528609 := by decide +kernel
private theorem row_94 : row 598 353 152 775 94 = 206303322 := by
  rw [row_eq_block 598 353 152 775 94]
  have h0 : block 598 353 152 775 94 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 94 0 16 = 137312491 := advance (by decide) h0 b_94_0
  have h2 : block 598 353 152 775 94 0 32 = 202774713 := advance (by decide) h1 b_94_1
  have h3 : block 598 353 152 775 94 0 36 = 206303322 := advance (by decide) h2 b_94_2
  exact h3
private theorem b_95_0 : block 598 353 152 775 95 0 16 = 131221261 := by decide +kernel
private theorem b_95_1 : block 598 353 152 775 95 16 32 = 58096822 := by decide +kernel
private theorem b_95_2 : block 598 353 152 775 95 32 35 = 1598222 := by decide +kernel
private theorem row_95 : row 598 353 152 775 95 = 190916305 := by
  rw [row_eq_block 598 353 152 775 95]
  have h0 : block 598 353 152 775 95 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 95 0 16 = 131221261 := advance (by decide) h0 b_95_0
  have h2 : block 598 353 152 775 95 0 32 = 189318083 := advance (by decide) h1 b_95_1
  have h3 : block 598 353 152 775 95 0 35 = 190916305 := advance (by decide) h2 b_95_2
  exact h3
private theorem b_96_0 : block 598 353 152 775 96 0 16 = 125012271 := by decide +kernel
private theorem b_96_1 : block 598 353 152 775 96 16 32 = 50583847 := by decide +kernel
private theorem b_96_2 : block 598 353 152 775 96 32 33 = 357605 := by decide +kernel
private theorem row_96 : row 598 353 152 775 96 = 175953723 := by
  rw [row_eq_block 598 353 152 775 96]
  have h0 : block 598 353 152 775 96 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 96 0 16 = 125012271 := advance (by decide) h0 b_96_0
  have h2 : block 598 353 152 775 96 0 32 = 175596118 := advance (by decide) h1 b_96_1
  have h3 : block 598 353 152 775 96 0 33 = 175953723 := advance (by decide) h2 b_96_2
  exact h3
private theorem b_97_0 : block 598 353 152 775 97 0 16 = 118684177 := by decide +kernel
private theorem b_97_1 : block 598 353 152 775 97 16 32 = 42903431 := by decide +kernel
private theorem row_97 : row 598 353 152 775 97 = 161587608 := by
  rw [row_eq_block 598 353 152 775 97]
  have h0 : block 598 353 152 775 97 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 97 0 16 = 118684177 := advance (by decide) h0 b_97_0
  have h2 : block 598 353 152 775 97 0 32 = 161587608 := advance (by decide) h1 b_97_1
  exact h2
private theorem b_98_0 : block 598 353 152 775 98 0 16 = 112235635 := by decide +kernel
private theorem b_98_1 : block 598 353 152 775 98 16 30 = 35432460 := by decide +kernel
private theorem row_98 : row 598 353 152 775 98 = 147668095 := by
  rw [row_eq_block 598 353 152 775 98]
  have h0 : block 598 353 152 775 98 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 98 0 16 = 112235635 := advance (by decide) h0 b_98_0
  have h2 : block 598 353 152 775 98 0 30 = 147668095 := advance (by decide) h1 b_98_1
  exact h2
private theorem b_99_0 : block 598 353 152 775 99 0 16 = 105663668 := by decide +kernel
private theorem b_99_1 : block 598 353 152 775 99 16 29 = 28705453 := by decide +kernel
private theorem row_99 : row 598 353 152 775 99 = 134369121 := by
  rw [row_eq_block 598 353 152 775 99]
  have h0 : block 598 353 152 775 99 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 99 0 16 = 105663668 := advance (by decide) h0 b_99_0
  have h2 : block 598 353 152 775 99 0 29 = 134369121 := advance (by decide) h1 b_99_1
  exact h2
private theorem b_100_0 : block 598 353 152 775 100 0 16 = 98966894 := by decide +kernel
private theorem b_100_1 : block 598 353 152 775 100 16 27 = 22572616 := by decide +kernel
private theorem row_100 : row 598 353 152 775 100 = 121539510 := by
  rw [row_eq_block 598 353 152 775 100]
  have h0 : block 598 353 152 775 100 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 100 0 16 = 98966894 := advance (by decide) h0 b_100_0
  have h2 : block 598 353 152 775 100 0 27 = 121539510 := advance (by decide) h1 b_100_1
  exact h2
private theorem b_101_0 : block 598 353 152 775 101 0 16 = 92140611 := by decide +kernel
private theorem b_101_1 : block 598 353 152 775 101 16 26 = 17214511 := by decide +kernel
private theorem row_101 : row 598 353 152 775 101 = 109355122 := by
  rw [row_eq_block 598 353 152 775 101]
  have h0 : block 598 353 152 775 101 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 101 0 16 = 92140611 := advance (by decide) h0 b_101_0
  have h2 : block 598 353 152 775 101 0 26 = 109355122 := advance (by decide) h1 b_101_1
  exact h2
private theorem b_102_0 : block 598 353 152 775 102 0 16 = 85185036 := by decide +kernel
private theorem b_102_1 : block 598 353 152 775 102 16 24 = 12478416 := by decide +kernel
private theorem row_102 : row 598 353 152 775 102 = 97663452 := by
  rw [row_eq_block 598 353 152 775 102]
  have h0 : block 598 353 152 775 102 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 102 0 16 = 85185036 := advance (by decide) h0 b_102_0
  have h2 : block 598 353 152 775 102 0 24 = 97663452 := advance (by decide) h1 b_102_1
  exact h2
private theorem b_103_0 : block 598 353 152 775 103 0 16 = 78093688 := by decide +kernel
private theorem b_103_1 : block 598 353 152 775 103 16 23 = 8548613 := by decide +kernel
private theorem row_103 : row 598 353 152 775 103 = 86642301 := by
  rw [row_eq_block 598 353 152 775 103]
  have h0 : block 598 353 152 775 103 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 103 0 16 = 78093688 := advance (by decide) h0 b_103_0
  have h2 : block 598 353 152 775 103 0 23 = 86642301 := advance (by decide) h1 b_103_1
  exact h2
private theorem b_104_0 : block 598 353 152 775 104 0 16 = 70868437 := by decide +kernel
private theorem b_104_1 : block 598 353 152 775 104 16 21 = 5269380 := by decide +kernel
private theorem row_104 : row 598 353 152 775 104 = 76137817 := by
  rw [row_eq_block 598 353 152 775 104]
  have h0 : block 598 353 152 775 104 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 104 0 16 = 70868437 := advance (by decide) h0 b_104_0
  have h2 : block 598 353 152 775 104 0 21 = 76137817 := advance (by decide) h1 b_104_1
  exact h2
private theorem b_105_0 : block 598 353 152 775 105 0 16 = 63500969 := by decide +kernel
private theorem b_105_1 : block 598 353 152 775 105 16 20 = 2828791 := by decide +kernel
private theorem row_105 : row 598 353 152 775 105 = 66329760 := by
  rw [row_eq_block 598 353 152 775 105]
  have h0 : block 598 353 152 775 105 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 105 0 16 = 63500969 := advance (by decide) h0 b_105_0
  have h2 : block 598 353 152 775 105 0 20 = 66329760 := advance (by decide) h1 b_105_1
  exact h2
private theorem b_106_0 : block 598 353 152 775 106 0 16 = 55994861 := by decide +kernel
private theorem b_106_1 : block 598 353 152 775 106 16 18 = 1068052 := by decide +kernel
private theorem row_106 : row 598 353 152 775 106 = 57062913 := by
  rw [row_eq_block 598 353 152 775 106]
  have h0 : block 598 353 152 775 106 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 106 0 16 = 55994861 := advance (by decide) h0 b_106_0
  have h2 : block 598 353 152 775 106 0 18 = 57062913 := advance (by decide) h1 b_106_1
  exact h2
private theorem b_107_0 : block 598 353 152 775 107 0 16 = 48339912 := by decide +kernel
private theorem b_107_1 : block 598 353 152 775 107 16 17 = 179101 := by decide +kernel
private theorem row_107 : row 598 353 152 775 107 = 48519013 := by
  rw [row_eq_block 598 353 152 775 107]
  have h0 : block 598 353 152 775 107 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 107 0 16 = 48339912 := advance (by decide) h0 b_107_0
  have h2 : block 598 353 152 775 107 0 17 = 48519013 := advance (by decide) h1 b_107_1
  exact h2
private theorem row_108 : row 598 353 152 775 108 = 40541460 := by decide +kernel
private theorem row_109 : row 598 353 152 775 109 = 33313986 := by decide +kernel
private theorem row_110 : row 598 353 152 775 110 = 26678590 := by decide +kernel
private theorem row_111 : row 598 353 152 775 111 = 20821017 := by decide +kernel
private theorem row_112 : row 598 353 152 775 112 = 15581847 := by decide +kernel
private theorem row_113 : row 598 353 152 775 113 = 11148856 := by decide +kernel
private theorem row_114 : row 598 353 152 775 114 = 7361187 := by decide +kernel
private theorem row_115 : row 598 353 152 775 115 = 4408665 := by decide +kernel
private theorem row_116 : row 598 353 152 775 116 = 2128978 := by decide +kernel
private theorem row_117 : row 598 353 152 775 117 = 714018 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (81 + r)) 37 = 6138560712 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (81 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (81 + r)) 1 = 447889392 := advanceRow h0 row_81
  have h2 : sumTo (fun r => row 598 353 152 775 (81 + r)) 2 = 874725075 := advanceRow h1 row_82
  have h3 : sumTo (fun r => row 598 353 152 775 (81 + r)) 3 = 1280952036 := advanceRow h2 row_83
  have h4 : sumTo (fun r => row 598 353 152 775 (81 + r)) 4 = 1666874098 := advanceRow h3 row_84
  have h5 : sumTo (fun r => row 598 353 152 775 (81 + r)) 5 = 2032956088 := advanceRow h4 row_85
  have h6 : sumTo (fun r => row 598 353 152 775 (81 + r)) 6 = 2379520476 := advanceRow h5 row_86
  have h7 : sumTo (fun r => row 598 353 152 775 (81 + r)) 7 = 2707052525 := advanceRow h6 row_87
  have h8 : sumTo (fun r => row 598 353 152 775 (81 + r)) 8 = 3015893930 := advanceRow h7 row_88
  have h9 : sumTo (fun r => row 598 353 152 775 (81 + r)) 9 = 3306550986 := advanceRow h8 row_89
  have h10 : sumTo (fun r => row 598 353 152 775 (81 + r)) 10 = 3579385191 := advanceRow h9 row_90
  have h11 : sumTo (fun r => row 598 353 152 775 (81 + r)) 11 = 3834924468 := advanceRow h10 row_91
  have h12 : sumTo (fun r => row 598 353 152 775 (81 + r)) 12 = 4073550700 := advanceRow h11 row_92
  have h13 : sumTo (fun r => row 598 353 152 775 (81 + r)) 13 = 4295814046 := advanceRow h12 row_93
  have h14 : sumTo (fun r => row 598 353 152 775 (81 + r)) 14 = 4502117368 := advanceRow h13 row_94
  have h15 : sumTo (fun r => row 598 353 152 775 (81 + r)) 15 = 4693033673 := advanceRow h14 row_95
  have h16 : sumTo (fun r => row 598 353 152 775 (81 + r)) 16 = 4868987396 := advanceRow h15 row_96
  have h17 : sumTo (fun r => row 598 353 152 775 (81 + r)) 17 = 5030575004 := advanceRow h16 row_97
  have h18 : sumTo (fun r => row 598 353 152 775 (81 + r)) 18 = 5178243099 := advanceRow h17 row_98
  have h19 : sumTo (fun r => row 598 353 152 775 (81 + r)) 19 = 5312612220 := advanceRow h18 row_99
  have h20 : sumTo (fun r => row 598 353 152 775 (81 + r)) 20 = 5434151730 := advanceRow h19 row_100
  have h21 : sumTo (fun r => row 598 353 152 775 (81 + r)) 21 = 5543506852 := advanceRow h20 row_101
  have h22 : sumTo (fun r => row 598 353 152 775 (81 + r)) 22 = 5641170304 := advanceRow h21 row_102
  have h23 : sumTo (fun r => row 598 353 152 775 (81 + r)) 23 = 5727812605 := advanceRow h22 row_103
  have h24 : sumTo (fun r => row 598 353 152 775 (81 + r)) 24 = 5803950422 := advanceRow h23 row_104
  have h25 : sumTo (fun r => row 598 353 152 775 (81 + r)) 25 = 5870280182 := advanceRow h24 row_105
  have h26 : sumTo (fun r => row 598 353 152 775 (81 + r)) 26 = 5927343095 := advanceRow h25 row_106
  have h27 : sumTo (fun r => row 598 353 152 775 (81 + r)) 27 = 5975862108 := advanceRow h26 row_107
  have h28 : sumTo (fun r => row 598 353 152 775 (81 + r)) 28 = 6016403568 := advanceRow h27 row_108
  have h29 : sumTo (fun r => row 598 353 152 775 (81 + r)) 29 = 6049717554 := advanceRow h28 row_109
  have h30 : sumTo (fun r => row 598 353 152 775 (81 + r)) 30 = 6076396144 := advanceRow h29 row_110
  have h31 : sumTo (fun r => row 598 353 152 775 (81 + r)) 31 = 6097217161 := advanceRow h30 row_111
  have h32 : sumTo (fun r => row 598 353 152 775 (81 + r)) 32 = 6112799008 := advanceRow h31 row_112
  have h33 : sumTo (fun r => row 598 353 152 775 (81 + r)) 33 = 6123947864 := advanceRow h32 row_113
  have h34 : sumTo (fun r => row 598 353 152 775 (81 + r)) 34 = 6131309051 := advanceRow h33 row_114
  have h35 : sumTo (fun r => row 598 353 152 775 (81 + r)) 35 = 6135717716 := advanceRow h34 row_115
  have h36 : sumTo (fun r => row 598 353 152 775 (81 + r)) 36 = 6137846694 := advanceRow h35 row_116
  have h37 : sumTo (fun r => row 598 353 152 775 (81 + r)) 37 = 6138560712 := advanceRow h36 row_117
  exact h37

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank15
