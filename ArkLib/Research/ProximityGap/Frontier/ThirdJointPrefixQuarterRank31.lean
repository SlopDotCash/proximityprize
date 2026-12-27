/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 109..145 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank31
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_109_0 : block 541 437 194 943 109 0 16 = 163816152 := by decide +kernel
private theorem b_109_1 : block 541 437 194 943 109 16 32 = 118730815 := by decide +kernel
private theorem b_109_2 : block 541 437 194 943 109 32 48 = 66351505 := by decide +kernel
private theorem b_109_3 : block 541 437 194 943 109 48 56 = 9070099 := by decide +kernel
private theorem row_109 : row 541 437 194 943 109 = 357968571 := by
  rw [row_eq_block 541 437 194 943 109]
  have h0 : block 541 437 194 943 109 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 109 0 16 = 163816152 := advance (by decide) h0 b_109_0
  have h2 : block 541 437 194 943 109 0 32 = 282546967 := advance (by decide) h1 b_109_1
  have h3 : block 541 437 194 943 109 0 48 = 348898472 := advance (by decide) h2 b_109_2
  have h4 : block 541 437 194 943 109 0 56 = 357968571 := advance (by decide) h3 b_109_3
  exact h4
private theorem b_110_0 : block 541 437 194 943 110 0 16 = 160251610 := by decide +kernel
private theorem b_110_1 : block 541 437 194 943 110 16 32 = 114360623 := by decide +kernel
private theorem b_110_2 : block 541 437 194 943 110 32 48 = 60755105 := by decide +kernel
private theorem b_110_3 : block 541 437 194 943 110 48 54 = 5996893 := by decide +kernel
private theorem row_110 : row 541 437 194 943 110 = 341364231 := by
  rw [row_eq_block 541 437 194 943 110]
  have h0 : block 541 437 194 943 110 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 110 0 16 = 160251610 := advance (by decide) h0 b_110_0
  have h2 : block 541 437 194 943 110 0 32 = 274612233 := advance (by decide) h1 b_110_1
  have h3 : block 541 437 194 943 110 0 48 = 335367338 := advance (by decide) h2 b_110_2
  have h4 : block 541 437 194 943 110 0 54 = 341364231 := advance (by decide) h3 b_110_3
  exact h4
private theorem b_111_0 : block 541 437 194 943 111 0 16 = 156600460 := by decide +kernel
private theorem b_111_1 : block 541 437 194 943 111 16 32 = 109884793 := by decide +kernel
private theorem b_111_2 : block 541 437 194 943 111 32 48 = 55014049 := by decide +kernel
private theorem b_111_3 : block 541 437 194 943 111 48 53 = 3595621 := by decide +kernel
private theorem row_111 : row 541 437 194 943 111 = 325094923 := by
  rw [row_eq_block 541 437 194 943 111]
  have h0 : block 541 437 194 943 111 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 111 0 16 = 156600460 := advance (by decide) h0 b_111_0
  have h2 : block 541 437 194 943 111 0 32 = 266485253 := advance (by decide) h1 b_111_1
  have h3 : block 541 437 194 943 111 0 48 = 321499302 := advance (by decide) h2 b_111_2
  have h4 : block 541 437 194 943 111 0 53 = 325094923 := advance (by decide) h3 b_111_3
  exact h4
private theorem b_112_0 : block 541 437 194 943 112 0 16 = 152861358 := by decide +kernel
private theorem b_112_1 : block 541 437 194 943 112 16 32 = 105305359 := by decide +kernel
private theorem b_112_2 : block 541 437 194 943 112 32 48 = 49141937 := by decide +kernel
private theorem b_112_3 : block 541 437 194 943 112 48 51 = 1738902 := by decide +kernel
private theorem row_112 : row 541 437 194 943 112 = 309047556 := by
  rw [row_eq_block 541 437 194 943 112]
  have h0 : block 541 437 194 943 112 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 112 0 16 = 152861358 := advance (by decide) h0 b_112_0
  have h2 : block 541 437 194 943 112 0 32 = 258166717 := advance (by decide) h1 b_112_1
  have h3 : block 541 437 194 943 112 0 48 = 307308654 := advance (by decide) h2 b_112_2
  have h4 : block 541 437 194 943 112 0 51 = 309047556 := advance (by decide) h3 b_112_3
  exact h4
private theorem b_113_0 : block 541 437 194 943 113 0 16 = 149032960 := by decide +kernel
private theorem b_113_1 : block 541 437 194 943 113 16 32 = 100614449 := by decide +kernel
private theorem b_113_2 : block 541 437 194 943 113 32 48 = 43120945 := by decide +kernel
private theorem b_113_3 : block 541 437 194 943 113 48 50 = 583748 := by decide +kernel
private theorem row_113 : row 541 437 194 943 113 = 293352102 := by
  rw [row_eq_block 541 437 194 943 113]
  have h0 : block 541 437 194 943 113 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 113 0 16 = 149032960 := advance (by decide) h0 b_113_0
  have h2 : block 541 437 194 943 113 0 32 = 249647409 := advance (by decide) h1 b_113_1
  have h3 : block 541 437 194 943 113 0 48 = 292768354 := advance (by decide) h2 b_113_2
  have h4 : block 541 437 194 943 113 0 50 = 293352102 := advance (by decide) h3 b_113_3
  exact h4
private theorem b_114_0 : block 541 437 194 943 114 0 16 = 145113922 := by decide +kernel
private theorem b_114_1 : block 541 437 194 943 114 16 32 = 95815477 := by decide +kernel
private theorem b_114_2 : block 541 437 194 943 114 32 48 = 36965057 := by decide +kernel
private theorem row_114 : row 541 437 194 943 114 = 277894456 := by
  rw [row_eq_block 541 437 194 943 114]
  have h0 : block 541 437 194 943 114 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 114 0 16 = 145113922 := advance (by decide) h0 b_114_0
  have h2 : block 541 437 194 943 114 0 32 = 240929399 := advance (by decide) h1 b_114_1
  have h3 : block 541 437 194 943 114 0 48 = 277894456 := advance (by decide) h2 b_114_2
  exact h3
private theorem b_115_0 : block 541 437 194 943 115 0 16 = 141102900 := by decide +kernel
private theorem b_115_1 : block 541 437 194 943 115 16 32 = 90899011 := by decide +kernel
private theorem b_115_2 : block 541 437 194 943 115 32 47 = 30804305 := by decide +kernel
private theorem row_115 : row 541 437 194 943 115 = 262806216 := by
  rw [row_eq_block 541 437 194 943 115]
  have h0 : block 541 437 194 943 115 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 115 0 16 = 141102900 := advance (by decide) h0 b_115_0
  have h2 : block 541 437 194 943 115 0 32 = 232001911 := advance (by decide) h1 b_115_1
  have h3 : block 541 437 194 943 115 0 47 = 262806216 := advance (by decide) h2 b_115_2
  exact h3
private theorem b_116_0 : block 541 437 194 943 116 0 16 = 136998550 := by decide +kernel
private theorem b_116_1 : block 541 437 194 943 116 16 32 = 85869899 := by decide +kernel
private theorem b_116_2 : block 541 437 194 943 116 32 45 = 25103796 := by decide +kernel
private theorem row_116 : row 541 437 194 943 116 = 247972245 := by
  rw [row_eq_block 541 437 194 943 116]
  have h0 : block 541 437 194 943 116 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 116 0 16 = 136998550 := advance (by decide) h0 b_116_0
  have h2 : block 541 437 194 943 116 0 32 = 222868449 := advance (by decide) h1 b_116_1
  have h3 : block 541 437 194 943 116 0 45 = 247972245 := advance (by decide) h2 b_116_2
  exact h3
private theorem b_117_0 : block 541 437 194 943 117 0 16 = 132799528 := by decide +kernel
private theorem b_117_1 : block 541 437 194 943 117 16 32 = 80717095 := by decide +kernel
private theorem b_117_2 : block 541 437 194 943 117 32 44 = 20009162 := by decide +kernel
private theorem row_117 : row 541 437 194 943 117 = 233525785 := by
  rw [row_eq_block 541 437 194 943 117]
  have h0 : block 541 437 194 943 117 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 117 0 16 = 132799528 := advance (by decide) h0 b_117_0
  have h2 : block 541 437 194 943 117 0 32 = 213516623 := advance (by decide) h1 b_117_1
  have h3 : block 541 437 194 943 117 0 44 = 233525785 := advance (by decide) h2 b_117_2
  exact h3
private theorem b_118_0 : block 541 437 194 943 118 0 16 = 128504490 := by decide +kernel
private theorem b_118_1 : block 541 437 194 943 118 16 32 = 75446935 := by decide +kernel
private theorem b_118_2 : block 541 437 194 943 118 32 42 = 15399224 := by decide +kernel
private theorem row_118 : row 541 437 194 943 118 = 219350649 := by
  rw [row_eq_block 541 437 194 943 118]
  have h0 : block 541 437 194 943 118 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 118 0 16 = 128504490 := advance (by decide) h0 b_118_0
  have h2 : block 541 437 194 943 118 0 32 = 203951425 := advance (by decide) h1 b_118_1
  have h3 : block 541 437 194 943 118 0 42 = 219350649 := advance (by decide) h2 b_118_2
  exact h3
private theorem b_119_0 : block 541 437 194 943 119 0 16 = 124112092 := by decide +kernel
private theorem b_119_1 : block 541 437 194 943 119 16 32 = 70046705 := by decide +kernel
private theorem b_119_2 : block 541 437 194 943 119 32 41 = 11422944 := by decide +kernel
private theorem row_119 : row 541 437 194 943 119 = 205581741 := by
  rw [row_eq_block 541 437 194 943 119]
  have h0 : block 541 437 194 943 119 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 119 0 16 = 124112092 := advance (by decide) h0 b_119_0
  have h2 : block 541 437 194 943 119 0 32 = 194158797 := advance (by decide) h1 b_119_1
  have h3 : block 541 437 194 943 119 0 41 = 205581741 := advance (by decide) h2 b_119_2
  exact h3
private theorem b_120_0 : block 541 437 194 943 120 0 16 = 119620990 := by decide +kernel
private theorem b_120_1 : block 541 437 194 943 120 16 32 = 64524283 := by decide +kernel
private theorem b_120_2 : block 541 437 194 943 120 32 39 = 7956533 := by decide +kernel
private theorem row_120 : row 541 437 194 943 120 = 192101806 := by
  rw [row_eq_block 541 437 194 943 120]
  have h0 : block 541 437 194 943 120 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 120 0 16 = 119620990 := advance (by decide) h0 b_120_0
  have h2 : block 541 437 194 943 120 0 32 = 184145273 := advance (by decide) h1 b_120_1
  have h3 : block 541 437 194 943 120 0 39 = 192101806 := advance (by decide) h2 b_120_2
  exact h3
private theorem b_121_0 : block 541 437 194 943 121 0 16 = 115029840 := by decide +kernel
private theorem b_121_1 : block 541 437 194 943 121 16 32 = 58865233 := by decide +kernel
private theorem b_121_2 : block 541 437 194 943 121 32 38 = 5152355 := by decide +kernel
private theorem row_121 : row 541 437 194 943 121 = 179047428 := by
  rw [row_eq_block 541 437 194 943 121]
  have h0 : block 541 437 194 943 121 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 121 0 16 = 115029840 := advance (by decide) h0 b_121_0
  have h2 : block 541 437 194 943 121 0 32 = 173895073 := advance (by decide) h1 b_121_1
  have h3 : block 541 437 194 943 121 0 38 = 179047428 := advance (by decide) h2 b_121_2
  exact h3
private theorem b_122_0 : block 541 437 194 943 122 0 16 = 110337298 := by decide +kernel
private theorem b_122_1 : block 541 437 194 943 122 16 32 = 53079029 := by decide +kernel
private theorem b_122_2 : block 541 437 194 943 122 32 36 = 2883939 := by decide +kernel
private theorem row_122 : row 541 437 194 943 122 = 166300266 := by
  rw [row_eq_block 541 437 194 943 122]
  have h0 : block 541 437 194 943 122 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 122 0 16 = 110337298 := advance (by decide) h0 b_122_0
  have h2 : block 541 437 194 943 122 0 32 = 163416327 := advance (by decide) h1 b_122_1
  have h3 : block 541 437 194 943 122 0 36 = 166300266 := advance (by decide) h2 b_122_2
  exact h3
private theorem b_123_0 : block 541 437 194 943 123 0 16 = 105542020 := by decide +kernel
private theorem b_123_1 : block 541 437 194 943 123 16 32 = 47149459 := by decide +kernel
private theorem b_123_2 : block 541 437 194 943 123 32 35 = 1307123 := by decide +kernel
private theorem row_123 : row 541 437 194 943 123 = 153998602 := by
  rw [row_eq_block 541 437 194 943 123]
  have h0 : block 541 437 194 943 123 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 123 0 16 = 105542020 := advance (by decide) h0 b_123_0
  have h2 : block 541 437 194 943 123 0 32 = 152691479 := advance (by decide) h1 b_123_1
  have h3 : block 541 437 194 943 123 0 35 = 153998602 := advance (by decide) h2 b_123_2
  exact h3
private theorem b_124_0 : block 541 437 194 943 124 0 16 = 100642662 := by decide +kernel
private theorem b_124_1 : block 541 437 194 943 124 16 32 = 41087647 := by decide +kernel
private theorem b_124_2 : block 541 437 194 943 124 32 33 = 292682 := by decide +kernel
private theorem row_124 : row 541 437 194 943 124 = 142022991 := by
  rw [row_eq_block 541 437 194 943 124]
  have h0 : block 541 437 194 943 124 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 124 0 16 = 100642662 := advance (by decide) h0 b_124_0
  have h2 : block 541 437 194 943 124 0 32 = 141730309 := advance (by decide) h1 b_124_1
  have h3 : block 541 437 194 943 124 0 33 = 142022991 := advance (by decide) h2 b_124_2
  exact h3
private theorem b_125_0 : block 541 437 194 943 125 0 16 = 95637880 := by decide +kernel
private theorem b_125_1 : block 541 437 194 943 125 16 32 = 34875551 := by decide +kernel
private theorem row_125 : row 541 437 194 943 125 = 130513431 := by
  rw [row_eq_block 541 437 194 943 125]
  have h0 : block 541 437 194 943 125 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 125 0 16 = 95637880 := advance (by decide) h0 b_125_0
  have h2 : block 541 437 194 943 125 0 32 = 130513431 := advance (by decide) h1 b_125_1
  exact h2
private theorem b_126_0 : block 541 437 194 943 126 0 16 = 90526330 := by decide +kernel
private theorem b_126_1 : block 541 437 194 943 126 16 30 = 28823025 := by decide +kernel
private theorem row_126 : row 541 437 194 943 126 = 119349355 := by
  rw [row_eq_block 541 437 194 943 126]
  have h0 : block 541 437 194 943 126 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 126 0 16 = 90526330 := advance (by decide) h0 b_126_0
  have h2 : block 541 437 194 943 126 0 30 = 119349355 := advance (by decide) h1 b_126_1
  exact h2
private theorem b_127_0 : block 541 437 194 943 127 0 16 = 85305206 := by decide +kernel
private theorem b_127_1 : block 541 437 194 943 127 16 29 = 23367289 := by decide +kernel
private theorem row_127 : row 541 437 194 943 127 = 108672495 := by
  rw [row_eq_block 541 437 194 943 127]
  have h0 : block 541 437 194 943 127 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 127 0 16 = 85305206 := advance (by decide) h0 b_127_0
  have h2 : block 541 437 194 943 127 0 29 = 108672495 := advance (by decide) h1 b_127_1
  exact h2
private theorem b_128_0 : block 541 437 194 943 128 0 16 = 79973126 := by decide +kernel
private theorem b_128_1 : block 541 437 194 943 128 16 27 = 18388018 := by decide +kernel
private theorem row_128 : row 541 437 194 943 128 = 98361144 := by
  rw [row_eq_block 541 437 194 943 128]
  have h0 : block 541 437 194 943 128 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 128 0 16 = 79973126 := advance (by decide) h0 b_128_0
  have h2 : block 541 437 194 943 128 0 27 = 98361144 := advance (by decide) h1 b_128_1
  exact h2
private theorem b_129_0 : block 541 437 194 943 129 0 16 = 74525730 := by decide +kernel
private theorem b_129_1 : block 541 437 194 943 129 16 26 = 14033056 := by decide +kernel
private theorem row_129 : row 541 437 194 943 129 = 88558786 := by
  rw [row_eq_block 541 437 194 943 129]
  have h0 : block 541 437 194 943 129 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 129 0 16 = 74525730 := advance (by decide) h0 b_129_0
  have h2 : block 541 437 194 943 129 0 26 = 88558786 := advance (by decide) h1 b_129_1
  exact h2
private theorem b_130_0 : block 541 437 194 943 130 0 16 = 68963064 := by decide +kernel
private theorem b_130_1 : block 541 437 194 943 130 16 24 = 10179492 := by decide +kernel
private theorem row_130 : row 541 437 194 943 130 = 79142556 := by
  rw [row_eq_block 541 437 194 943 130]
  have h0 : block 541 437 194 943 130 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 130 0 16 = 68963064 := advance (by decide) h0 b_130_0
  have h2 : block 541 437 194 943 130 0 24 = 79142556 := advance (by decide) h1 b_130_1
  exact h2
private theorem b_131_0 : block 541 437 194 943 131 0 16 = 63279160 := by decide +kernel
private theorem b_131_1 : block 541 437 194 943 131 16 23 = 6978548 := by decide +kernel
private theorem row_131 : row 541 437 194 943 131 = 70257708 := by
  rw [row_eq_block 541 437 194 943 131]
  have h0 : block 541 437 194 943 131 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 131 0 16 = 63279160 := advance (by decide) h0 b_131_0
  have h2 : block 541 437 194 943 131 0 23 = 70257708 := advance (by decide) h1 b_131_1
  exact h2
private theorem b_132_0 : block 541 437 194 943 132 0 16 = 57475546 := by decide +kernel
private theorem b_132_1 : block 541 437 194 943 132 16 21 = 4304655 := by decide +kernel
private theorem row_132 : row 541 437 194 943 132 = 61780201 := by
  rw [row_eq_block 541 437 194 943 132]
  have h0 : block 541 437 194 943 132 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 132 0 16 = 57475546 := advance (by decide) h0 b_132_0
  have h2 : block 541 437 194 943 132 0 21 = 61780201 := advance (by decide) h1 b_132_1
  exact h2
private theorem b_133_0 : block 541 437 194 943 133 0 16 = 51544592 := by decide +kernel
private theorem b_133_1 : block 541 437 194 943 133 16 20 = 2312485 := by decide +kernel
private theorem row_133 : row 541 437 194 943 133 = 53857077 := by
  rw [row_eq_block 541 437 194 943 133]
  have h0 : block 541 437 194 943 133 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 133 0 16 = 51544592 := advance (by decide) h0 b_133_0
  have h2 : block 541 437 194 943 133 0 20 = 53857077 := advance (by decide) h1 b_133_1
  exact h2
private theorem b_134_0 : block 541 437 194 943 134 0 16 = 45489362 := by decide +kernel
private theorem b_134_1 : block 541 437 194 943 134 16 18 = 873739 := by decide +kernel
private theorem row_134 : row 541 437 194 943 134 = 46363101 := by
  rw [row_eq_block 541 437 194 943 134]
  have h0 : block 541 437 194 943 134 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 134 0 16 = 45489362 := advance (by decide) h0 b_134_0
  have h2 : block 541 437 194 943 134 0 18 = 46363101 := advance (by decide) h1 b_134_1
  exact h2
private theorem b_135_0 : block 541 437 194 943 135 0 16 = 39300510 := by decide +kernel
private theorem b_135_1 : block 541 437 194 943 135 16 17 = 146611 := by decide +kernel
private theorem row_135 : row 541 437 194 943 135 = 39447121 := by
  rw [row_eq_block 541 437 194 943 135]
  have h0 : block 541 437 194 943 135 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 135 0 16 = 39300510 := advance (by decide) h0 b_135_0
  have h2 : block 541 437 194 943 135 0 17 = 39447121 := advance (by decide) h1 b_135_1
  exact h2
private theorem row_136 : row 541 437 194 943 136 = 32982690 := by decide +kernel
private theorem row_137 : row 541 437 194 943 137 = 27120480 := by decide +kernel
private theorem row_138 : row 541 437 194 943 138 = 21732814 := by decide +kernel
private theorem row_139 : row 541 437 194 943 139 = 16972206 := by decide +kernel
private theorem row_140 : row 541 437 194 943 140 = 12709731 := by decide +kernel
private theorem row_141 : row 541 437 194 943 141 = 9099763 := by decide +kernel
private theorem row_142 : row 541 437 194 943 142 = 6012111 := by decide +kernel
private theorem row_143 : row 541 437 194 943 143 = 3603027 := by decide +kernel
private theorem row_144 : row 541 437 194 943 144 = 1741036 := by decide +kernel
private theorem row_145 : row 541 437 194 943 145 = 584286 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (109 + r)) 37 = 4936290687 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (109 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (109 + r)) 1 = 357968571 := advanceRow h0 row_109
  have h2 : sumTo (fun r => row 541 437 194 943 (109 + r)) 2 = 699332802 := advanceRow h1 row_110
  have h3 : sumTo (fun r => row 541 437 194 943 (109 + r)) 3 = 1024427725 := advanceRow h2 row_111
  have h4 : sumTo (fun r => row 541 437 194 943 (109 + r)) 4 = 1333475281 := advanceRow h3 row_112
  have h5 : sumTo (fun r => row 541 437 194 943 (109 + r)) 5 = 1626827383 := advanceRow h4 row_113
  have h6 : sumTo (fun r => row 541 437 194 943 (109 + r)) 6 = 1904721839 := advanceRow h5 row_114
  have h7 : sumTo (fun r => row 541 437 194 943 (109 + r)) 7 = 2167528055 := advanceRow h6 row_115
  have h8 : sumTo (fun r => row 541 437 194 943 (109 + r)) 8 = 2415500300 := advanceRow h7 row_116
  have h9 : sumTo (fun r => row 541 437 194 943 (109 + r)) 9 = 2649026085 := advanceRow h8 row_117
  have h10 : sumTo (fun r => row 541 437 194 943 (109 + r)) 10 = 2868376734 := advanceRow h9 row_118
  have h11 : sumTo (fun r => row 541 437 194 943 (109 + r)) 11 = 3073958475 := advanceRow h10 row_119
  have h12 : sumTo (fun r => row 541 437 194 943 (109 + r)) 12 = 3266060281 := advanceRow h11 row_120
  have h13 : sumTo (fun r => row 541 437 194 943 (109 + r)) 13 = 3445107709 := advanceRow h12 row_121
  have h14 : sumTo (fun r => row 541 437 194 943 (109 + r)) 14 = 3611407975 := advanceRow h13 row_122
  have h15 : sumTo (fun r => row 541 437 194 943 (109 + r)) 15 = 3765406577 := advanceRow h14 row_123
  have h16 : sumTo (fun r => row 541 437 194 943 (109 + r)) 16 = 3907429568 := advanceRow h15 row_124
  have h17 : sumTo (fun r => row 541 437 194 943 (109 + r)) 17 = 4037942999 := advanceRow h16 row_125
  have h18 : sumTo (fun r => row 541 437 194 943 (109 + r)) 18 = 4157292354 := advanceRow h17 row_126
  have h19 : sumTo (fun r => row 541 437 194 943 (109 + r)) 19 = 4265964849 := advanceRow h18 row_127
  have h20 : sumTo (fun r => row 541 437 194 943 (109 + r)) 20 = 4364325993 := advanceRow h19 row_128
  have h21 : sumTo (fun r => row 541 437 194 943 (109 + r)) 21 = 4452884779 := advanceRow h20 row_129
  have h22 : sumTo (fun r => row 541 437 194 943 (109 + r)) 22 = 4532027335 := advanceRow h21 row_130
  have h23 : sumTo (fun r => row 541 437 194 943 (109 + r)) 23 = 4602285043 := advanceRow h22 row_131
  have h24 : sumTo (fun r => row 541 437 194 943 (109 + r)) 24 = 4664065244 := advanceRow h23 row_132
  have h25 : sumTo (fun r => row 541 437 194 943 (109 + r)) 25 = 4717922321 := advanceRow h24 row_133
  have h26 : sumTo (fun r => row 541 437 194 943 (109 + r)) 26 = 4764285422 := advanceRow h25 row_134
  have h27 : sumTo (fun r => row 541 437 194 943 (109 + r)) 27 = 4803732543 := advanceRow h26 row_135
  have h28 : sumTo (fun r => row 541 437 194 943 (109 + r)) 28 = 4836715233 := advanceRow h27 row_136
  have h29 : sumTo (fun r => row 541 437 194 943 (109 + r)) 29 = 4863835713 := advanceRow h28 row_137
  have h30 : sumTo (fun r => row 541 437 194 943 (109 + r)) 30 = 4885568527 := advanceRow h29 row_138
  have h31 : sumTo (fun r => row 541 437 194 943 (109 + r)) 31 = 4902540733 := advanceRow h30 row_139
  have h32 : sumTo (fun r => row 541 437 194 943 (109 + r)) 32 = 4915250464 := advanceRow h31 row_140
  have h33 : sumTo (fun r => row 541 437 194 943 (109 + r)) 33 = 4924350227 := advanceRow h32 row_141
  have h34 : sumTo (fun r => row 541 437 194 943 (109 + r)) 34 = 4930362338 := advanceRow h33 row_142
  have h35 : sumTo (fun r => row 541 437 194 943 (109 + r)) 35 = 4933965365 := advanceRow h34 row_143
  have h36 : sumTo (fun r => row 541 437 194 943 (109 + r)) 36 = 4935706401 := advanceRow h35 row_144
  have h37 : sumTo (fun r => row 541 437 194 943 (109 + r)) 37 = 4936290687 := advanceRow h36 row_145
  exact h37

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank31
