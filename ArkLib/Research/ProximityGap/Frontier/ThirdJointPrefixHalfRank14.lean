/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 63..80 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank14
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_63_0 : block 598 353 152 775 63 0 16 = 275002005 := by decide +kernel
private theorem b_63_1 : block 598 353 152 775 63 16 32 = 231604906 := by decide +kernel
private theorem b_63_2 : block 598 353 152 775 63 32 48 = 184363013 := by decide +kernel
private theorem b_63_3 : block 598 353 152 775 63 48 64 = 128836796 := by decide +kernel
private theorem b_63_4 : block 598 353 152 775 63 64 80 = 58095239 := by decide +kernel
private theorem b_63_5 : block 598 353 152 775 63 80 83 = 1598222 := by decide +kernel
private theorem row_63 : row 598 353 152 775 63 = 879500181 := by
  rw [row_eq_block 598 353 152 775 63]
  have h0 : block 598 353 152 775 63 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 63 0 16 = 275002005 := advance (by decide) h0 b_63_0
  have h2 : block 598 353 152 775 63 0 32 = 506606911 := advance (by decide) h1 b_63_1
  have h3 : block 598 353 152 775 63 0 48 = 690969924 := advance (by decide) h2 b_63_2
  have h4 : block 598 353 152 775 63 0 64 = 819806720 := advance (by decide) h3 b_63_3
  have h5 : block 598 353 152 775 63 0 80 = 877901959 := advance (by decide) h4 b_63_4
  have h6 : block 598 353 152 775 63 0 83 = 879500181 := advance (by decide) h5 b_63_5
  exact h6
private theorem b_64_0 : block 598 353 152 775 64 0 16 = 271902535 := by decide +kernel
private theorem b_64_1 : block 598 353 152 775 64 16 32 = 227778908 := by decide +kernel
private theorem b_64_2 : block 598 353 152 775 64 32 48 = 179716028 := by decide +kernel
private theorem b_64_3 : block 598 353 152 775 64 48 64 = 122906464 := by decide +kernel
private theorem b_64_4 : block 598 353 152 775 64 64 80 = 50583847 := by decide +kernel
private theorem b_64_5 : block 598 353 152 775 64 80 81 = 357605 := by decide +kernel
private theorem row_64 : row 598 353 152 775 64 = 853245387 := by
  rw [row_eq_block 598 353 152 775 64]
  have h0 : block 598 353 152 775 64 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 64 0 16 = 271902535 := advance (by decide) h0 b_64_0
  have h2 : block 598 353 152 775 64 0 32 = 499681443 := advance (by decide) h1 b_64_1
  have h3 : block 598 353 152 775 64 0 48 = 679397471 := advance (by decide) h2 b_64_2
  have h4 : block 598 353 152 775 64 0 64 = 802303935 := advance (by decide) h3 b_64_3
  have h5 : block 598 353 152 775 64 0 80 = 852887782 := advance (by decide) h4 b_64_4
  have h6 : block 598 353 152 775 64 0 81 = 853245387 := advance (by decide) h5 b_64_5
  exact h6
private theorem b_65_0 : block 598 353 152 775 65 0 16 = 268726281 := by decide +kernel
private theorem b_65_1 : block 598 353 152 775 65 16 32 = 223866142 := by decide +kernel
private theorem b_65_2 : block 598 353 152 775 65 32 48 = 174958354 := by decide +kernel
private theorem b_65_3 : block 598 353 152 775 65 48 64 = 116829632 := by decide +kernel
private theorem b_65_4 : block 598 353 152 775 65 64 80 = 42903431 := by decide +kernel
private theorem row_65 : row 598 353 152 775 65 = 827283840 := by
  rw [row_eq_block 598 353 152 775 65]
  have h0 : block 598 353 152 775 65 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 65 0 16 = 268726281 := advance (by decide) h0 b_65_0
  have h2 : block 598 353 152 775 65 0 32 = 492592423 := advance (by decide) h1 b_65_1
  have h3 : block 598 353 152 775 65 0 48 = 667550777 := advance (by decide) h2 b_65_2
  have h4 : block 598 353 152 775 65 0 64 = 784380409 := advance (by decide) h3 b_65_3
  have h5 : block 598 353 152 775 65 0 80 = 827283840 := advance (by decide) h4 b_65_4
  exact h5
private theorem b_66_0 : block 598 353 152 775 66 0 16 = 265471931 := by decide +kernel
private theorem b_66_1 : block 598 353 152 775 66 16 32 = 219865296 := by decide +kernel
private theorem b_66_2 : block 598 353 152 775 66 32 48 = 170094296 := by decide +kernel
private theorem b_66_3 : block 598 353 152 775 66 48 64 = 110620320 := by decide +kernel
private theorem b_66_4 : block 598 353 152 775 66 64 78 = 35432460 := by decide +kernel
private theorem row_66 : row 598 353 152 775 66 = 801484303 := by
  rw [row_eq_block 598 353 152 775 66]
  have h0 : block 598 353 152 775 66 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 66 0 16 = 265471931 := advance (by decide) h0 b_66_0
  have h2 : block 598 353 152 775 66 0 32 = 485337227 := advance (by decide) h1 b_66_1
  have h3 : block 598 353 152 775 66 0 48 = 655431523 := advance (by decide) h2 b_66_2
  have h4 : block 598 353 152 775 66 0 64 = 766051843 := advance (by decide) h3 b_66_3
  have h5 : block 598 353 152 775 66 0 78 = 801484303 := advance (by decide) h4 b_66_4
  exact h5
private theorem b_67_0 : block 598 353 152 775 67 0 16 = 262138173 := by decide +kernel
private theorem b_67_1 : block 598 353 152 775 67 16 32 = 215775058 := by decide +kernel
private theorem b_67_2 : block 598 353 152 775 67 32 48 = 165113517 := by decide +kernel
private theorem b_67_3 : block 598 353 152 775 67 48 64 = 104260288 := by decide +kernel
private theorem b_67_4 : block 598 353 152 775 67 64 77 = 28705453 := by decide +kernel
private theorem row_67 : row 598 353 152 775 67 = 775992489 := by
  rw [row_eq_block 598 353 152 775 67]
  have h0 : block 598 353 152 775 67 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 67 0 16 = 262138173 := advance (by decide) h0 b_67_0
  have h2 : block 598 353 152 775 67 0 32 = 477913231 := advance (by decide) h1 b_67_1
  have h3 : block 598 353 152 775 67 0 48 = 643026748 := advance (by decide) h2 b_67_2
  have h4 : block 598 353 152 775 67 0 64 = 747287036 := advance (by decide) h3 b_67_3
  have h5 : block 598 353 152 775 67 0 77 = 775992489 := advance (by decide) h4 b_67_4
  exact h5
private theorem b_68_0 : block 598 353 152 775 68 0 16 = 258723695 := by decide +kernel
private theorem b_68_1 : block 598 353 152 775 68 16 32 = 211594116 := by decide +kernel
private theorem b_68_2 : block 598 353 152 775 68 32 48 = 160021767 := by decide +kernel
private theorem b_68_3 : block 598 353 152 775 68 48 64 = 97763936 := by decide +kernel
private theorem b_68_4 : block 598 353 152 775 68 64 75 = 22572616 := by decide +kernel
private theorem row_68 : row 598 353 152 775 68 = 750676130 := by
  rw [row_eq_block 598 353 152 775 68]
  have h0 : block 598 353 152 775 68 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 68 0 16 = 258723695 := advance (by decide) h0 b_68_0
  have h2 : block 598 353 152 775 68 0 32 = 470317811 := advance (by decide) h1 b_68_1
  have h3 : block 598 353 152 775 68 0 48 = 630339578 := advance (by decide) h2 b_68_2
  have h4 : block 598 353 152 775 68 0 64 = 728103514 := advance (by decide) h3 b_68_3
  have h5 : block 598 353 152 775 68 0 75 = 750676130 := advance (by decide) h4 b_68_4
  exact h5
private theorem b_69_0 : block 598 353 152 775 69 0 16 = 255227185 := by decide +kernel
private theorem b_69_1 : block 598 353 152 775 69 16 32 = 207321158 := by decide +kernel
private theorem b_69_2 : block 598 353 152 775 69 32 48 = 154807072 := by decide +kernel
private theorem b_69_3 : block 598 353 152 775 69 48 64 = 91112640 := by decide +kernel
private theorem b_69_4 : block 598 353 152 775 69 64 74 = 17214511 := by decide +kernel
private theorem row_69 : row 598 353 152 775 69 = 725682566 := by
  rw [row_eq_block 598 353 152 775 69]
  have h0 : block 598 353 152 775 69 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 69 0 16 = 255227185 := advance (by decide) h0 b_69_0
  have h2 : block 598 353 152 775 69 0 32 = 462548343 := advance (by decide) h1 b_69_1
  have h3 : block 598 353 152 775 69 0 48 = 617355415 := advance (by decide) h2 b_69_2
  have h4 : block 598 353 152 775 69 0 64 = 708468055 := advance (by decide) h3 b_69_3
  have h5 : block 598 353 152 775 69 0 74 = 725682566 := advance (by decide) h4 b_69_4
  exact h5
private theorem b_70_0 : block 598 353 152 775 70 0 16 = 251647331 := by decide +kernel
private theorem b_70_1 : block 598 353 152 775 70 16 32 = 202954872 := by decide +kernel
private theorem b_70_2 : block 598 353 152 775 70 32 48 = 149476677 := by decide +kernel
private theorem b_70_3 : block 598 353 152 775 70 48 64 = 84321184 := by decide +kernel
private theorem b_70_4 : block 598 353 152 775 70 64 72 = 12478416 := by decide +kernel
private theorem row_70 : row 598 353 152 775 70 = 700878480 := by
  rw [row_eq_block 598 353 152 775 70]
  have h0 : block 598 353 152 775 70 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 70 0 16 = 251647331 := advance (by decide) h0 b_70_0
  have h2 : block 598 353 152 775 70 0 32 = 454602203 := advance (by decide) h1 b_70_1
  have h3 : block 598 353 152 775 70 0 48 = 604078880 := advance (by decide) h2 b_70_2
  have h4 : block 598 353 152 775 70 0 64 = 688400064 := advance (by decide) h3 b_70_3
  have h5 : block 598 353 152 775 70 0 72 = 700878480 := advance (by decide) h4 b_70_4
  exact h5
private theorem b_71_0 : block 598 353 152 775 71 0 16 = 247982821 := by decide +kernel
private theorem b_71_1 : block 598 353 152 775 71 16 32 = 198493946 := by decide +kernel
private theorem b_71_2 : block 598 353 152 775 71 32 48 = 144016917 := by decide +kernel
private theorem b_71_3 : block 598 353 152 775 71 48 64 = 77370560 := by decide +kernel
private theorem b_71_4 : block 598 353 152 775 71 64 71 = 8548613 := by decide +kernel
private theorem row_71 : row 598 353 152 775 71 = 676412857 := by
  rw [row_eq_block 598 353 152 775 71]
  have h0 : block 598 353 152 775 71 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 71 0 16 = 247982821 := advance (by decide) h0 b_71_0
  have h2 : block 598 353 152 775 71 0 32 = 446476767 := advance (by decide) h1 b_71_1
  have h3 : block 598 353 152 775 71 0 48 = 590493684 := advance (by decide) h2 b_71_2
  have h4 : block 598 353 152 775 71 0 64 = 667864244 := advance (by decide) h3 b_71_3
  have h5 : block 598 353 152 775 71 0 71 = 676412857 := advance (by decide) h4 b_71_4
  exact h5
private theorem b_72_0 : block 598 353 152 775 72 0 16 = 244232343 := by decide +kernel
private theorem b_72_1 : block 598 353 152 775 72 16 32 = 193937068 := by decide +kernel
private theorem b_72_2 : block 598 353 152 775 72 32 48 = 138436586 := by decide +kernel
private theorem b_72_3 : block 598 353 152 775 72 48 64 = 70275936 := by decide +kernel
private theorem b_72_4 : block 598 353 152 775 72 64 69 = 5269380 := by decide +kernel
private theorem row_72 : row 598 353 152 775 72 = 652151313 := by
  rw [row_eq_block 598 353 152 775 72]
  have h0 : block 598 353 152 775 72 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 72 0 16 = 244232343 := advance (by decide) h0 b_72_0
  have h2 : block 598 353 152 775 72 0 32 = 438169411 := advance (by decide) h1 b_72_1
  have h3 : block 598 353 152 775 72 0 48 = 576605997 := advance (by decide) h2 b_72_2
  have h4 : block 598 353 152 775 72 0 64 = 646881933 := advance (by decide) h3 b_72_3
  have h5 : block 598 353 152 775 72 0 69 = 652151313 := advance (by decide) h4 b_72_4
  exact h5
private theorem b_73_0 : block 598 353 152 775 73 0 16 = 240394585 := by decide +kernel
private theorem b_73_1 : block 598 353 152 775 73 16 32 = 189282926 := by decide +kernel
private theorem b_73_2 : block 598 353 152 775 73 32 48 = 132720274 := by decide +kernel
private theorem b_73_3 : block 598 353 152 775 73 48 64 = 63017920 := by decide +kernel
private theorem b_73_4 : block 598 353 152 775 73 64 68 = 2828791 := by decide +kernel
private theorem row_73 : row 598 353 152 775 73 = 628244496 := by
  rw [row_eq_block 598 353 152 775 73]
  have h0 : block 598 353 152 775 73 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 73 0 16 = 240394585 := advance (by decide) h0 b_73_0
  have h2 : block 598 353 152 775 73 0 32 = 429677511 := advance (by decide) h1 b_73_1
  have h3 : block 598 353 152 775 73 0 48 = 562397785 := advance (by decide) h2 b_73_2
  have h4 : block 598 353 152 775 73 0 64 = 625415705 := advance (by decide) h3 b_73_3
  have h5 : block 598 353 152 775 73 0 68 = 628244496 := advance (by decide) h4 b_73_4
  exact h5
private theorem b_74_0 : block 598 353 152 775 74 0 16 = 236468235 := by decide +kernel
private theorem b_74_1 : block 598 353 152 775 74 16 32 = 184530208 := by decide +kernel
private theorem b_74_2 : block 598 353 152 775 74 32 48 = 126878378 := by decide +kernel
private theorem b_74_3 : block 598 353 152 775 74 48 64 = 55612064 := by decide +kernel
private theorem b_74_4 : block 598 353 152 775 74 64 66 = 1068052 := by decide +kernel
private theorem row_74 : row 598 353 152 775 74 = 604556937 := by
  rw [row_eq_block 598 353 152 775 74]
  have h0 : block 598 353 152 775 74 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 74 0 16 = 236468235 := advance (by decide) h0 b_74_0
  have h2 : block 598 353 152 775 74 0 32 = 420998443 := advance (by decide) h1 b_74_1
  have h3 : block 598 353 152 775 74 0 48 = 547876821 := advance (by decide) h2 b_74_2
  have h4 : block 598 353 152 775 74 0 64 = 603488885 := advance (by decide) h3 b_74_3
  have h5 : block 598 353 152 775 74 0 66 = 604556937 := advance (by decide) h4 b_74_4
  exact h5
private theorem b_75_0 : block 598 353 152 775 75 0 16 = 232451981 := by decide +kernel
private theorem b_75_1 : block 598 353 152 775 75 16 32 = 179677602 := by decide +kernel
private theorem b_75_2 : block 598 353 152 775 75 32 48 = 120893689 := by decide +kernel
private theorem b_75_3 : block 598 353 152 775 75 48 64 = 48038592 := by decide +kernel
private theorem b_75_4 : block 598 353 152 775 75 64 65 = 179101 := by decide +kernel
private theorem row_75 : row 598 353 152 775 75 = 581240965 := by
  rw [row_eq_block 598 353 152 775 75]
  have h0 : block 598 353 152 775 75 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 75 0 16 = 232451981 := advance (by decide) h0 b_75_0
  have h2 : block 598 353 152 775 75 0 32 = 412129583 := advance (by decide) h1 b_75_1
  have h3 : block 598 353 152 775 75 0 48 = 533023272 := advance (by decide) h2 b_75_2
  have h4 : block 598 353 152 775 75 0 64 = 581061864 := advance (by decide) h3 b_75_3
  have h5 : block 598 353 152 775 75 0 65 = 581240965 := advance (by decide) h4 b_75_4
  exact h5
private theorem b_76_0 : block 598 353 152 775 76 0 16 = 228344511 := by decide +kernel
private theorem b_76_1 : block 598 353 152 775 76 16 32 = 174723792 := by decide +kernel
private theorem b_76_2 : block 598 353 152 775 76 32 48 = 114778265 := by decide +kernel
private theorem b_76_3 : block 598 353 152 775 76 48 63 = 40313440 := by decide +kernel
private theorem row_76 : row 598 353 152 775 76 = 558160008 := by
  rw [row_eq_block 598 353 152 775 76]
  have h0 : block 598 353 152 775 76 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 76 0 16 = 228344511 := advance (by decide) h0 b_76_0
  have h2 : block 598 353 152 775 76 0 32 = 403068303 := advance (by decide) h1 b_76_1
  have h3 : block 598 353 152 775 76 0 48 = 517846568 := advance (by decide) h2 b_76_2
  have h4 : block 598 353 152 775 76 0 63 = 558160008 := advance (by decide) h3 b_76_3
  exact h4
private theorem b_77_0 : block 598 353 152 775 77 0 16 = 224144513 := by decide +kernel
private theorem b_77_1 : block 598 353 152 775 77 16 32 = 169666981 := by decide +kernel
private theorem b_77_2 : block 598 353 152 775 77 32 48 = 108513529 := by decide +kernel
private theorem b_77_3 : block 598 353 152 775 77 48 62 = 33143071 := by decide +kernel
private theorem row_77 : row 598 353 152 775 77 = 535468094 := by
  rw [row_eq_block 598 353 152 775 77]
  have h0 : block 598 353 152 775 77 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 77 0 16 = 224144513 := advance (by decide) h0 b_77_0
  have h2 : block 598 353 152 775 77 0 32 = 393811494 := advance (by decide) h1 b_77_1
  have h3 : block 598 353 152 775 77 0 48 = 502325023 := advance (by decide) h2 b_77_2
  have h4 : block 598 353 152 775 77 0 62 = 535468094 := advance (by decide) h3 b_77_3
  exact h4
private theorem b_78_0 : block 598 353 152 775 78 0 16 = 219850675 := by decide +kernel
private theorem b_78_1 : block 598 353 152 775 78 16 32 = 164505350 := by decide +kernel
private theorem b_78_2 : block 598 353 152 775 78 32 48 = 102113753 := by decide +kernel
private theorem b_78_3 : block 598 353 152 775 78 48 60 = 26557752 := by decide +kernel
private theorem row_78 : row 598 353 152 775 78 = 513027530 := by
  rw [row_eq_block 598 353 152 775 78]
  have h0 : block 598 353 152 775 78 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 78 0 16 = 219850675 := advance (by decide) h0 b_78_0
  have h2 : block 598 353 152 775 78 0 32 = 384356025 := advance (by decide) h1 b_78_1
  have h3 : block 598 353 152 775 78 0 48 = 486469778 := advance (by decide) h2 b_78_2
  have h4 : block 598 353 152 775 78 0 60 = 513027530 := advance (by decide) h3 b_78_3
  exact h4
private theorem b_79_0 : block 598 353 152 775 79 0 16 = 215461685 := by decide +kernel
private theorem b_79_1 : block 598 353 152 775 79 16 32 = 159235114 := by decide +kernel
private theorem b_79_2 : block 598 353 152 775 79 32 48 = 95560441 := by decide +kernel
private theorem b_79_3 : block 598 353 152 775 79 48 59 = 20736821 := by decide +kernel
private theorem row_79 : row 598 353 152 775 79 = 490994061 := by
  rw [row_eq_block 598 353 152 775 79]
  have h0 : block 598 353 152 775 79 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 79 0 16 = 215461685 := advance (by decide) h0 b_79_0
  have h2 : block 598 353 152 775 79 0 32 = 374696799 := advance (by decide) h1 b_79_1
  have h3 : block 598 353 152 775 79 0 48 = 470257240 := advance (by decide) h2 b_79_2
  have h4 : block 598 353 152 775 79 0 59 = 490994061 := advance (by decide) h3 b_79_3
  exact h4
private theorem b_80_0 : block 598 353 152 775 80 0 16 = 210976231 := by decide +kernel
private theorem b_80_1 : block 598 353 152 775 80 16 32 = 153855835 := by decide +kernel
private theorem b_80_2 : block 598 353 152 775 80 32 48 = 88868249 := by decide +kernel
private theorem b_80_3 : block 598 353 152 775 80 48 57 = 15528540 := by decide +kernel
private theorem row_80 : row 598 353 152 775 80 = 469228855 := by
  rw [row_eq_block 598 353 152 775 80]
  have h0 : block 598 353 152 775 80 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 80 0 16 = 210976231 := advance (by decide) h0 b_80_0
  have h2 : block 598 353 152 775 80 0 32 = 364832066 := advance (by decide) h1 b_80_1
  have h3 : block 598 353 152 775 80 0 48 = 453700315 := advance (by decide) h2 b_80_2
  have h4 : block 598 353 152 775 80 0 57 = 469228855 := advance (by decide) h3 b_80_3
  exact h4

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (63 + r)) 18 = 12024228492 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (63 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (63 + r)) 1 = 879500181 := advanceRow h0 row_63
  have h2 : sumTo (fun r => row 598 353 152 775 (63 + r)) 2 = 1732745568 := advanceRow h1 row_64
  have h3 : sumTo (fun r => row 598 353 152 775 (63 + r)) 3 = 2560029408 := advanceRow h2 row_65
  have h4 : sumTo (fun r => row 598 353 152 775 (63 + r)) 4 = 3361513711 := advanceRow h3 row_66
  have h5 : sumTo (fun r => row 598 353 152 775 (63 + r)) 5 = 4137506200 := advanceRow h4 row_67
  have h6 : sumTo (fun r => row 598 353 152 775 (63 + r)) 6 = 4888182330 := advanceRow h5 row_68
  have h7 : sumTo (fun r => row 598 353 152 775 (63 + r)) 7 = 5613864896 := advanceRow h6 row_69
  have h8 : sumTo (fun r => row 598 353 152 775 (63 + r)) 8 = 6314743376 := advanceRow h7 row_70
  have h9 : sumTo (fun r => row 598 353 152 775 (63 + r)) 9 = 6991156233 := advanceRow h8 row_71
  have h10 : sumTo (fun r => row 598 353 152 775 (63 + r)) 10 = 7643307546 := advanceRow h9 row_72
  have h11 : sumTo (fun r => row 598 353 152 775 (63 + r)) 11 = 8271552042 := advanceRow h10 row_73
  have h12 : sumTo (fun r => row 598 353 152 775 (63 + r)) 12 = 8876108979 := advanceRow h11 row_74
  have h13 : sumTo (fun r => row 598 353 152 775 (63 + r)) 13 = 9457349944 := advanceRow h12 row_75
  have h14 : sumTo (fun r => row 598 353 152 775 (63 + r)) 14 = 10015509952 := advanceRow h13 row_76
  have h15 : sumTo (fun r => row 598 353 152 775 (63 + r)) 15 = 10550978046 := advanceRow h14 row_77
  have h16 : sumTo (fun r => row 598 353 152 775 (63 + r)) 16 = 11064005576 := advanceRow h15 row_78
  have h17 : sumTo (fun r => row 598 353 152 775 (63 + r)) 17 = 11554999637 := advanceRow h16 row_79
  have h18 : sumTo (fun r => row 598 353 152 775 (63 + r)) 18 = 12024228492 := advanceRow h17 row_80
  exact h18

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank14
