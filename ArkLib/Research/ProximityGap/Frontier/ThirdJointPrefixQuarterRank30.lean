/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 91..108 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank30
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_91_0 : block 541 437 194 943 91 0 16 = 214700100 := by decide +kernel
private theorem b_91_1 : block 541 437 194 943 91 16 32 = 182099737 := by decide +kernel
private theorem b_91_2 : block 541 437 194 943 91 32 48 = 146320795 := by decide +kernel
private theorem b_91_3 : block 541 437 194 943 91 48 64 = 103428936 := by decide +kernel
private theorem b_91_4 : block 541 437 194 943 91 64 80 = 47148047 := by decide +kernel
private theorem b_91_5 : block 541 437 194 943 91 80 83 = 1307123 := by decide +kernel
private theorem row_91 : row 541 437 194 943 91 = 695004738 := by
  rw [row_eq_block 541 437 194 943 91]
  have h0 : block 541 437 194 943 91 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 91 0 16 = 214700100 := advance (by decide) h0 b_91_0
  have h2 : block 541 437 194 943 91 0 32 = 396799837 := advance (by decide) h1 b_91_1
  have h3 : block 541 437 194 943 91 0 48 = 543120632 := advance (by decide) h2 b_91_2
  have h4 : block 541 437 194 943 91 0 64 = 646549568 := advance (by decide) h3 b_91_3
  have h5 : block 541 437 194 943 91 0 80 = 693697615 := advance (by decide) h4 b_91_4
  have h6 : block 541 437 194 943 91 0 83 = 695004738 := advance (by decide) h5 b_91_5
  exact h6
private theorem b_92_0 : block 541 437 194 943 92 0 16 = 212464678 := by decide +kernel
private theorem b_92_1 : block 541 437 194 943 92 16 32 = 179259131 := by decide +kernel
private theorem b_92_2 : block 541 437 194 943 92 32 48 = 142783685 := by decide +kernel
private theorem b_92_3 : block 541 437 194 943 92 48 64 = 98774488 := by decide +kernel
private theorem b_92_4 : block 541 437 194 943 92 64 80 = 41087647 := by decide +kernel
private theorem b_92_5 : block 541 437 194 943 92 80 81 = 292682 := by decide +kernel
private theorem row_92 : row 541 437 194 943 92 = 674662311 := by
  rw [row_eq_block 541 437 194 943 92]
  have h0 : block 541 437 194 943 92 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 92 0 16 = 212464678 := advance (by decide) h0 b_92_0
  have h2 : block 541 437 194 943 92 0 32 = 391723809 := advance (by decide) h1 b_92_1
  have h3 : block 541 437 194 943 92 0 48 = 534507494 := advance (by decide) h2 b_92_2
  have h4 : block 541 437 194 943 92 0 64 = 633281982 := advance (by decide) h3 b_92_3
  have h5 : block 541 437 194 943 92 0 80 = 674369629 := advance (by decide) h4 b_92_4
  have h6 : block 541 437 194 943 92 0 81 = 674662311 := advance (by decide) h5 b_92_5
  exact h6
private theorem b_93_0 : block 541 437 194 943 93 0 16 = 210166840 := by decide +kernel
private theorem b_93_1 : block 541 437 194 943 93 16 32 = 176345869 := by decide +kernel
private theorem b_93_2 : block 541 437 194 943 93 32 48 = 139151395 := by decide +kernel
private theorem b_93_3 : block 541 437 194 943 93 48 64 = 93990872 := by decide +kernel
private theorem b_93_4 : block 541 437 194 943 93 64 80 = 34875551 := by decide +kernel
private theorem row_93 : row 541 437 194 943 93 = 654530527 := by
  rw [row_eq_block 541 437 194 943 93]
  have h0 : block 541 437 194 943 93 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 93 0 16 = 210166840 := advance (by decide) h0 b_93_0
  have h2 : block 541 437 194 943 93 0 32 = 386512709 := advance (by decide) h1 b_93_1
  have h3 : block 541 437 194 943 93 0 48 = 525664104 := advance (by decide) h2 b_93_2
  have h4 : block 541 437 194 943 93 0 64 = 619654976 := advance (by decide) h3 b_93_3
  have h5 : block 541 437 194 943 93 0 80 = 654530527 := advance (by decide) h4 b_93_4
  exact h5
private theorem b_94_0 : block 541 437 194 943 94 0 16 = 207805242 := by decide +kernel
private theorem b_94_1 : block 541 437 194 943 94 16 32 = 173358607 := by decide +kernel
private theorem b_94_2 : block 541 437 194 943 94 32 48 = 135427457 := by decide +kernel
private theorem b_94_3 : block 541 437 194 943 94 48 64 = 89090280 := by decide +kernel
private theorem b_94_4 : block 541 437 194 943 94 64 78 = 28823025 := by decide +kernel
private theorem row_94 : row 541 437 194 943 94 = 634504611 := by
  rw [row_eq_block 541 437 194 943 94]
  have h0 : block 541 437 194 943 94 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 94 0 16 = 207805242 := advance (by decide) h0 b_94_0
  have h2 : block 541 437 194 943 94 0 32 = 381163849 := advance (by decide) h1 b_94_1
  have h3 : block 541 437 194 943 94 0 48 = 516591306 := advance (by decide) h2 b_94_2
  have h4 : block 541 437 194 943 94 0 64 = 605681586 := advance (by decide) h3 b_94_3
  have h5 : block 541 437 194 943 94 0 78 = 634504611 := advance (by decide) h4 b_94_4
  exact h5
private theorem b_95_0 : block 541 437 194 943 95 0 16 = 205378540 := by decide +kernel
private theorem b_95_1 : block 541 437 194 943 95 16 32 = 170296001 := by decide +kernel
private theorem b_95_2 : block 541 437 194 943 95 32 48 = 131602585 := by decide +kernel
private theorem b_95_3 : block 541 437 194 943 95 48 64 = 84056296 := by decide +kernel
private theorem b_95_4 : block 541 437 194 943 95 64 77 = 23367289 := by decide +kernel
private theorem row_95 : row 541 437 194 943 95 = 614700711 := by
  rw [row_eq_block 541 437 194 943 95]
  have h0 : block 541 437 194 943 95 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 95 0 16 = 205378540 := advance (by decide) h0 b_95_0
  have h2 : block 541 437 194 943 95 0 32 = 375674541 := advance (by decide) h1 b_95_1
  have h3 : block 541 437 194 943 95 0 48 = 507277126 := advance (by decide) h2 b_95_2
  have h4 : block 541 437 194 943 95 0 64 = 591333422 := advance (by decide) h3 b_95_3
  have h5 : block 541 437 194 943 95 0 77 = 614700711 := advance (by decide) h4 b_95_4
  exact h5
private theorem b_96_0 : block 541 437 194 943 96 0 16 = 202885390 := by decide +kernel
private theorem b_96_1 : block 541 437 194 943 96 16 32 = 167156707 := by decide +kernel
private theorem b_96_2 : block 541 437 194 943 96 32 48 = 127681589 := by decide +kernel
private theorem b_96_3 : block 541 437 194 943 96 48 64 = 78901496 := by decide +kernel
private theorem b_96_4 : block 541 437 194 943 96 64 75 = 18388018 := by decide +kernel
private theorem row_96 : row 541 437 194 943 96 = 595013200 := by
  rw [row_eq_block 541 437 194 943 96]
  have h0 : block 541 437 194 943 96 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 96 0 16 = 202885390 := advance (by decide) h0 b_96_0
  have h2 : block 541 437 194 943 96 0 32 = 370042097 := advance (by decide) h1 b_96_1
  have h3 : block 541 437 194 943 96 0 48 = 497723686 := advance (by decide) h2 b_96_2
  have h4 : block 541 437 194 943 96 0 64 = 576625182 := advance (by decide) h3 b_96_3
  have h5 : block 541 437 194 943 96 0 75 = 595013200 := advance (by decide) h4 b_96_4
  exact h5
private theorem b_97_0 : block 541 437 194 943 97 0 16 = 200324448 := by decide +kernel
private theorem b_97_1 : block 541 437 194 943 97 16 32 = 163939381 := by decide +kernel
private theorem b_97_2 : block 541 437 194 943 97 32 48 = 123653725 := by decide +kernel
private theorem b_97_3 : block 541 437 194 943 97 48 64 = 73609080 := by decide +kernel
private theorem b_97_4 : block 541 437 194 943 97 64 74 = 14033056 := by decide +kernel
private theorem row_97 : row 541 437 194 943 97 = 575559690 := by
  rw [row_eq_block 541 437 194 943 97]
  have h0 : block 541 437 194 943 97 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 97 0 16 = 200324448 := advance (by decide) h0 b_97_0
  have h2 : block 541 437 194 943 97 0 32 = 364263829 := advance (by decide) h1 b_97_1
  have h3 : block 541 437 194 943 97 0 48 = 487917554 := advance (by decide) h2 b_97_2
  have h4 : block 541 437 194 943 97 0 64 = 561526634 := advance (by decide) h3 b_97_3
  have h5 : block 541 437 194 943 97 0 74 = 575559690 := advance (by decide) h4 b_97_4
  exact h5
private theorem b_98_0 : block 541 437 194 943 98 0 16 = 197694370 := by decide +kernel
private theorem b_98_1 : block 541 437 194 943 98 16 32 = 160642679 := by decide +kernel
private theorem b_98_2 : block 541 437 194 943 98 32 48 = 119525135 := by decide +kernel
private theorem b_98_3 : block 541 437 194 943 98 48 64 = 68192008 := by decide +kernel
private theorem b_98_4 : block 541 437 194 943 98 64 72 = 10179492 := by decide +kernel
private theorem row_98 : row 541 437 194 943 98 = 556233684 := by
  rw [row_eq_block 541 437 194 943 98]
  have h0 : block 541 437 194 943 98 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 98 0 16 = 197694370 := advance (by decide) h0 b_98_0
  have h2 : block 541 437 194 943 98 0 32 = 358337049 := advance (by decide) h1 b_98_1
  have h3 : block 541 437 194 943 98 0 48 = 477862184 := advance (by decide) h2 b_98_2
  have h4 : block 541 437 194 943 98 0 64 = 546054192 := advance (by decide) h3 b_98_3
  have h5 : block 541 437 194 943 98 0 72 = 556233684 := advance (by decide) h4 b_98_4
  exact h5
private theorem b_99_0 : block 541 437 194 943 99 0 16 = 194993812 := by decide +kernel
private theorem b_99_1 : block 541 437 194 943 99 16 32 = 157265257 := by decide +kernel
private theorem b_99_2 : block 541 437 194 943 99 32 48 = 115283563 := by decide +kernel
private theorem b_99_3 : block 541 437 194 943 99 48 64 = 62633096 := by decide +kernel
private theorem b_99_4 : block 541 437 194 943 99 64 71 = 6978548 := by decide +kernel
private theorem row_99 : row 541 437 194 943 99 = 537154276 := by
  rw [row_eq_block 541 437 194 943 99]
  have h0 : block 541 437 194 943 99 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 99 0 16 = 194993812 := advance (by decide) h0 b_99_0
  have h2 : block 541 437 194 943 99 0 32 = 352259069 := advance (by decide) h1 b_99_1
  have h3 : block 541 437 194 943 99 0 48 = 467542632 := advance (by decide) h2 b_99_2
  have h4 : block 541 437 194 943 99 0 64 = 530175728 := advance (by decide) h3 b_99_3
  have h5 : block 541 437 194 943 99 0 71 = 537154276 := advance (by decide) h4 b_99_4
  exact h5
private theorem b_100_0 : block 541 437 194 943 100 0 16 = 192221430 := by decide +kernel
private theorem b_100_1 : block 541 437 194 943 100 16 32 = 153805771 := by decide +kernel
private theorem b_100_2 : block 541 437 194 943 100 32 48 = 110936537 := by decide +kernel
private theorem b_100_3 : block 541 437 194 943 100 48 64 = 56945688 := by decide +kernel
private theorem b_100_4 : block 541 437 194 943 100 64 69 = 4304655 := by decide +kernel
private theorem row_100 : row 541 437 194 943 100 = 518214081 := by
  rw [row_eq_block 541 437 194 943 100]
  have h0 : block 541 437 194 943 100 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 100 0 16 = 192221430 := advance (by decide) h0 b_100_0
  have h2 : block 541 437 194 943 100 0 32 = 346027201 := advance (by decide) h1 b_100_1
  have h3 : block 541 437 194 943 100 0 48 = 456963738 := advance (by decide) h2 b_100_2
  have h4 : block 541 437 194 943 100 0 64 = 513909426 := advance (by decide) h3 b_100_3
  have h5 : block 541 437 194 943 100 0 69 = 518214081 := advance (by decide) h4 b_100_4
  exact h5
private theorem b_101_0 : block 541 437 194 943 101 0 16 = 189375880 := by decide +kernel
private theorem b_101_1 : block 541 437 194 943 101 16 32 = 150262877 := by decide +kernel
private theorem b_101_2 : block 541 437 194 943 101 32 48 = 106470235 := by decide +kernel
private theorem b_101_3 : block 541 437 194 943 101 48 64 = 51112216 := by decide +kernel
private theorem b_101_4 : block 541 437 194 943 101 64 68 = 2312485 := by decide +kernel
private theorem row_101 : row 541 437 194 943 101 = 499533693 := by
  rw [row_eq_block 541 437 194 943 101]
  have h0 : block 541 437 194 943 101 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 101 0 16 = 189375880 := advance (by decide) h0 b_101_0
  have h2 : block 541 437 194 943 101 0 32 = 339638757 := advance (by decide) h1 b_101_1
  have h3 : block 541 437 194 943 101 0 48 = 446108992 := advance (by decide) h2 b_101_2
  have h4 : block 541 437 194 943 101 0 64 = 497221208 := advance (by decide) h3 b_101_3
  have h5 : block 541 437 194 943 101 0 68 = 499533693 := advance (by decide) h4 b_101_4
  exact h5
private theorem b_102_0 : block 541 437 194 943 102 0 16 = 186455818 := by decide +kernel
private theorem b_102_1 : block 541 437 194 943 102 16 32 = 146635231 := by decide +kernel
private theorem b_102_2 : block 541 437 194 943 102 32 48 = 101893625 := by decide +kernel
private theorem b_102_3 : block 541 437 194 943 102 48 64 = 45146408 := by decide +kernel
private theorem b_102_4 : block 541 437 194 943 102 64 66 = 873739 := by decide +kernel
private theorem row_102 : row 541 437 194 943 102 = 481004821 := by
  rw [row_eq_block 541 437 194 943 102]
  have h0 : block 541 437 194 943 102 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 102 0 16 = 186455818 := advance (by decide) h0 b_102_0
  have h2 : block 541 437 194 943 102 0 32 = 333091049 := advance (by decide) h1 b_102_1
  have h3 : block 541 437 194 943 102 0 48 = 434984674 := advance (by decide) h2 b_102_2
  have h4 : block 541 437 194 943 102 0 64 = 480131082 := advance (by decide) h3 b_102_3
  have h5 : block 541 437 194 943 102 0 66 = 481004821 := advance (by decide) h4 b_102_4
  exact h5
private theorem b_103_0 : block 541 437 194 943 103 0 16 = 183459900 := by decide +kernel
private theorem b_103_1 : block 541 437 194 943 103 16 32 = 142921489 := by decide +kernel
private theorem b_103_2 : block 541 437 194 943 103 32 48 = 97191265 := by decide +kernel
private theorem b_103_3 : block 541 437 194 943 103 48 64 = 39030312 := by decide +kernel
private theorem b_103_4 : block 541 437 194 943 103 64 65 = 146611 := by decide +kernel
private theorem row_103 : row 541 437 194 943 103 = 462749577 := by
  rw [row_eq_block 541 437 194 943 103]
  have h0 : block 541 437 194 943 103 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 103 0 16 = 183459900 := advance (by decide) h0 b_103_0
  have h2 : block 541 437 194 943 103 0 32 = 326381389 := advance (by decide) h1 b_103_1
  have h3 : block 541 437 194 943 103 0 48 = 423572654 := advance (by decide) h2 b_103_2
  have h4 : block 541 437 194 943 103 0 64 = 462602966 := advance (by decide) h3 b_103_3
  have h5 : block 541 437 194 943 103 0 65 = 462749577 := advance (by decide) h4 b_103_4
  exact h5
private theorem b_104_0 : block 541 437 194 943 104 0 16 = 180386782 := by decide +kernel
private theorem b_104_1 : block 541 437 194 943 104 16 32 = 139120307 := by decide +kernel
private theorem b_104_2 : block 541 437 194 943 104 32 48 = 92373617 := by decide +kernel
private theorem b_104_3 : block 541 437 194 943 104 48 63 = 32778040 := by decide +kernel
private theorem row_104 : row 541 437 194 943 104 = 444658746 := by
  rw [row_eq_block 541 437 194 943 104]
  have h0 : block 541 437 194 943 104 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 104 0 16 = 180386782 := advance (by decide) h0 b_104_0
  have h2 : block 541 437 194 943 104 0 32 = 319507089 := advance (by decide) h1 b_104_1
  have h3 : block 541 437 194 943 104 0 48 = 411880706 := advance (by decide) h2 b_104_2
  have h4 : block 541 437 194 943 104 0 63 = 444658746 := advance (by decide) h3 b_104_3
  exact h4
private theorem b_105_0 : block 541 437 194 943 105 0 16 = 177235120 := by decide +kernel
private theorem b_105_1 : block 541 437 194 943 105 16 32 = 135229921 := by decide +kernel
private theorem b_105_2 : block 541 437 194 943 105 32 48 = 87423985 := by decide +kernel
private theorem b_105_3 : block 541 437 194 943 105 48 62 = 26966950 := by decide +kernel
private theorem row_105 : row 541 437 194 943 105 = 426855976 := by
  rw [row_eq_block 541 437 194 943 105]
  have h0 : block 541 437 194 943 105 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 105 0 16 = 177235120 := advance (by decide) h0 b_105_0
  have h2 : block 541 437 194 943 105 0 32 = 312465041 := advance (by decide) h1 b_105_1
  have h3 : block 541 437 194 943 105 0 48 = 399889026 := advance (by decide) h2 b_105_2
  have h4 : block 541 437 194 943 105 0 62 = 426855976 := advance (by decide) h3 b_105_3
  exact h4
private theorem b_106_0 : block 541 437 194 943 106 0 16 = 174003570 := by decide +kernel
private theorem b_106_1 : block 541 437 194 943 106 16 32 = 131248549 := by decide +kernel
private theorem b_106_2 : block 541 437 194 943 106 32 48 = 82354817 := by decide +kernel
private theorem b_106_3 : block 541 437 194 943 106 48 60 = 21624174 := by decide +kernel
private theorem row_106 : row 541 437 194 943 106 = 409231110 := by
  rw [row_eq_block 541 437 194 943 106]
  have h0 : block 541 437 194 943 106 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 106 0 16 = 174003570 := advance (by decide) h0 b_106_0
  have h2 : block 541 437 194 943 106 0 32 = 305252119 := advance (by decide) h1 b_106_1
  have h3 : block 541 437 194 943 106 0 48 = 387606936 := advance (by decide) h2 b_106_2
  have h4 : block 541 437 194 943 106 0 60 = 409231110 := advance (by decide) h3 b_106_3
  exact h4
private theorem b_107_0 : block 541 437 194 943 107 0 16 = 170690788 := by decide +kernel
private theorem b_107_1 : block 541 437 194 943 107 16 32 = 127172675 := by decide +kernel
private theorem b_107_2 : block 541 437 194 943 107 32 48 = 77149441 := by decide +kernel
private theorem b_107_3 : block 541 437 194 943 107 48 59 = 16896446 := by decide +kernel
private theorem row_107 : row 541 437 194 943 107 = 391909350 := by
  rw [row_eq_block 541 437 194 943 107]
  have h0 : block 541 437 194 943 107 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 107 0 16 = 170690788 := advance (by decide) h0 b_107_0
  have h2 : block 541 437 194 943 107 0 32 = 297863463 := advance (by decide) h1 b_107_1
  have h3 : block 541 437 194 943 107 0 48 = 375012904 := advance (by decide) h2 b_107_2
  have h4 : block 541 437 194 943 107 0 59 = 391909350 := advance (by decide) h3 b_107_3
  exact h4
private theorem b_108_0 : block 541 437 194 943 108 0 16 = 167295430 := by decide +kernel
private theorem b_108_1 : block 541 437 194 943 108 16 32 = 123001735 := by decide +kernel
private theorem b_108_2 : block 541 437 194 943 108 32 48 = 71820689 := by decide +kernel
private theorem b_108_3 : block 541 437 194 943 108 48 57 = 12661725 := by decide +kernel
private theorem row_108 : row 541 437 194 943 108 = 374779579 := by
  rw [row_eq_block 541 437 194 943 108]
  have h0 : block 541 437 194 943 108 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 108 0 16 = 167295430 := advance (by decide) h0 b_108_0
  have h2 : block 541 437 194 943 108 0 32 = 290297165 := advance (by decide) h1 b_108_1
  have h3 : block 541 437 194 943 108 0 48 = 362117854 := advance (by decide) h2 b_108_2
  have h4 : block 541 437 194 943 108 0 57 = 374779579 := advance (by decide) h3 b_108_3
  exact h4

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (91 + r)) 18 = 9546300681 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (91 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (91 + r)) 1 = 695004738 := advanceRow h0 row_91
  have h2 : sumTo (fun r => row 541 437 194 943 (91 + r)) 2 = 1369667049 := advanceRow h1 row_92
  have h3 : sumTo (fun r => row 541 437 194 943 (91 + r)) 3 = 2024197576 := advanceRow h2 row_93
  have h4 : sumTo (fun r => row 541 437 194 943 (91 + r)) 4 = 2658702187 := advanceRow h3 row_94
  have h5 : sumTo (fun r => row 541 437 194 943 (91 + r)) 5 = 3273402898 := advanceRow h4 row_95
  have h6 : sumTo (fun r => row 541 437 194 943 (91 + r)) 6 = 3868416098 := advanceRow h5 row_96
  have h7 : sumTo (fun r => row 541 437 194 943 (91 + r)) 7 = 4443975788 := advanceRow h6 row_97
  have h8 : sumTo (fun r => row 541 437 194 943 (91 + r)) 8 = 5000209472 := advanceRow h7 row_98
  have h9 : sumTo (fun r => row 541 437 194 943 (91 + r)) 9 = 5537363748 := advanceRow h8 row_99
  have h10 : sumTo (fun r => row 541 437 194 943 (91 + r)) 10 = 6055577829 := advanceRow h9 row_100
  have h11 : sumTo (fun r => row 541 437 194 943 (91 + r)) 11 = 6555111522 := advanceRow h10 row_101
  have h12 : sumTo (fun r => row 541 437 194 943 (91 + r)) 12 = 7036116343 := advanceRow h11 row_102
  have h13 : sumTo (fun r => row 541 437 194 943 (91 + r)) 13 = 7498865920 := advanceRow h12 row_103
  have h14 : sumTo (fun r => row 541 437 194 943 (91 + r)) 14 = 7943524666 := advanceRow h13 row_104
  have h15 : sumTo (fun r => row 541 437 194 943 (91 + r)) 15 = 8370380642 := advanceRow h14 row_105
  have h16 : sumTo (fun r => row 541 437 194 943 (91 + r)) 16 = 8779611752 := advanceRow h15 row_106
  have h17 : sumTo (fun r => row 541 437 194 943 (91 + r)) 17 = 9171521102 := advanceRow h16 row_107
  have h18 : sumTo (fun r => row 541 437 194 943 (91 + r)) 18 = 9546300681 := advanceRow h17 row_108
  exact h18

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank30
