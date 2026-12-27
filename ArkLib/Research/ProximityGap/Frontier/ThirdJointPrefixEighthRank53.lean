/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 113..126 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank53
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_113_0 : block 530 525 231 1220 113 0 16 = 217540431 := by decide +kernel
private theorem b_113_1 : block 530 525 231 1220 113 16 32 = 190800926 := by decide +kernel
private theorem b_113_2 : block 530 525 231 1220 113 32 48 = 161497754 := by decide +kernel
private theorem b_113_3 : block 530 525 231 1220 113 48 64 = 127889895 := by decide +kernel
private theorem b_113_4 : block 530 525 231 1220 113 64 80 = 83617369 := by decide +kernel
private theorem b_113_5 : block 530 525 231 1220 113 80 94 = 25848371 := by decide +kernel
private theorem row_113 : row 530 525 231 1220 113 = 807194746 := by
  rw [row_eq_block 530 525 231 1220 113]
  have h0 : block 530 525 231 1220 113 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 113 0 16 = 217540431 := advance (by decide) h0 b_113_0
  have h2 : block 530 525 231 1220 113 0 32 = 408341357 := advance (by decide) h1 b_113_1
  have h3 : block 530 525 231 1220 113 0 48 = 569839111 := advance (by decide) h2 b_113_2
  have h4 : block 530 525 231 1220 113 0 64 = 697729006 := advance (by decide) h3 b_113_3
  have h5 : block 530 525 231 1220 113 0 80 = 781346375 := advance (by decide) h4 b_113_4
  have h6 : block 530 525 231 1220 113 0 94 = 807194746 := advance (by decide) h5 b_113_5
  exact h6
private theorem b_114_0 : block 530 525 231 1220 114 0 16 = 215852603 := by decide +kernel
private theorem b_114_1 : block 530 525 231 1220 114 16 32 = 188605536 := by decide +kernel
private theorem b_114_2 : block 530 525 231 1220 114 32 48 = 158739135 := by decide +kernel
private theorem b_114_3 : block 530 525 231 1220 114 48 64 = 124274023 := by decide +kernel
private theorem b_114_4 : block 530 525 231 1220 114 64 80 = 78787033 := by decide +kernel
private theorem b_114_5 : block 530 525 231 1220 114 80 92 = 20730424 := by decide +kernel
private theorem row_114 : row 530 525 231 1220 114 = 786988754 := by
  rw [row_eq_block 530 525 231 1220 114]
  have h0 : block 530 525 231 1220 114 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 114 0 16 = 215852603 := advance (by decide) h0 b_114_0
  have h2 : block 530 525 231 1220 114 0 32 = 404458139 := advance (by decide) h1 b_114_1
  have h3 : block 530 525 231 1220 114 0 48 = 563197274 := advance (by decide) h2 b_114_2
  have h4 : block 530 525 231 1220 114 0 64 = 687471297 := advance (by decide) h3 b_114_3
  have h5 : block 530 525 231 1220 114 0 80 = 766258330 := advance (by decide) h4 b_114_4
  have h6 : block 530 525 231 1220 114 0 92 = 786988754 := advance (by decide) h5 b_114_5
  exact h6
private theorem b_115_0 : block 530 525 231 1220 115 0 16 = 214114855 := by decide +kernel
private theorem b_115_1 : block 530 525 231 1220 115 16 32 = 186349986 := by decide +kernel
private theorem b_115_2 : block 530 525 231 1220 115 32 48 = 155907611 := by decide +kernel
private theorem b_115_3 : block 530 525 231 1220 115 48 64 = 120547815 := by decide +kernel
private theorem b_115_4 : block 530 525 231 1220 115 64 80 = 73823833 := by decide +kernel
private theorem b_115_5 : block 530 525 231 1220 115 80 91 = 16200575 := by decide +kernel
private theorem row_115 : row 530 525 231 1220 115 = 766944675 := by
  rw [row_eq_block 530 525 231 1220 115]
  have h0 : block 530 525 231 1220 115 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 115 0 16 = 214114855 := advance (by decide) h0 b_115_0
  have h2 : block 530 525 231 1220 115 0 32 = 400464841 := advance (by decide) h1 b_115_1
  have h3 : block 530 525 231 1220 115 0 48 = 556372452 := advance (by decide) h2 b_115_2
  have h4 : block 530 525 231 1220 115 0 64 = 676920267 := advance (by decide) h3 b_115_3
  have h5 : block 530 525 231 1220 115 0 80 = 750744100 := advance (by decide) h4 b_115_4
  have h6 : block 530 525 231 1220 115 0 91 = 766944675 := advance (by decide) h5 b_115_5
  exact h6
private theorem b_116_0 : block 530 525 231 1220 116 0 16 = 212325843 := by decide +kernel
private theorem b_116_1 : block 530 525 231 1220 116 16 32 = 184032932 := by decide +kernel
private theorem b_116_2 : block 530 525 231 1220 116 32 48 = 153002468 := by decide +kernel
private theorem b_116_3 : block 530 525 231 1220 116 48 64 = 116721703 := by decide +kernel
private theorem b_116_4 : block 530 525 231 1220 116 64 80 = 68740249 := by decide +kernel
private theorem b_116_5 : block 530 525 231 1220 116 80 89 = 12142140 := by decide +kernel
private theorem row_116 : row 530 525 231 1220 116 = 746965335 := by
  rw [row_eq_block 530 525 231 1220 116]
  have h0 : block 530 525 231 1220 116 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 116 0 16 = 212325843 := advance (by decide) h0 b_116_0
  have h2 : block 530 525 231 1220 116 0 32 = 396358775 := advance (by decide) h1 b_116_1
  have h3 : block 530 525 231 1220 116 0 48 = 549361243 := advance (by decide) h2 b_116_2
  have h4 : block 530 525 231 1220 116 0 64 = 666082946 := advance (by decide) h3 b_116_3
  have h5 : block 530 525 231 1220 116 0 80 = 734823195 := advance (by decide) h4 b_116_4
  have h6 : block 530 525 231 1220 116 0 89 = 746965335 := advance (by decide) h5 b_116_5
  exact h6
private theorem b_117_0 : block 530 525 231 1220 117 0 16 = 210484223 := by decide +kernel
private theorem b_117_1 : block 530 525 231 1220 117 16 32 = 181653030 := by decide +kernel
private theorem b_117_2 : block 530 525 231 1220 117 32 48 = 150019392 := by decide +kernel
private theorem b_117_3 : block 530 525 231 1220 117 48 64 = 112781031 := by decide +kernel
private theorem b_117_4 : block 530 525 231 1220 117 64 80 = 63519577 := by decide +kernel
private theorem b_117_5 : block 530 525 231 1220 117 80 88 = 8699223 := by decide +kernel
private theorem row_117 : row 530 525 231 1220 117 = 727156476 := by
  rw [row_eq_block 530 525 231 1220 117]
  have h0 : block 530 525 231 1220 117 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 117 0 16 = 210484223 := advance (by decide) h0 b_117_0
  have h2 : block 530 525 231 1220 117 0 32 = 392137253 := advance (by decide) h1 b_117_1
  have h3 : block 530 525 231 1220 117 0 48 = 542156645 := advance (by decide) h2 b_117_2
  have h4 : block 530 525 231 1220 117 0 64 = 654937676 := advance (by decide) h3 b_117_3
  have h5 : block 530 525 231 1220 117 0 80 = 718457253 := advance (by decide) h4 b_117_4
  have h6 : block 530 525 231 1220 117 0 88 = 727156476 := advance (by decide) h5 b_117_5
  exact h6
private theorem b_118_0 : block 530 525 231 1220 118 0 16 = 208588651 := by decide +kernel
private theorem b_118_1 : block 530 525 231 1220 118 16 32 = 179208936 := by decide +kernel
private theorem b_118_2 : block 530 525 231 1220 118 32 48 = 146958716 := by decide +kernel
private theorem b_118_3 : block 530 525 231 1220 118 48 64 = 108736615 := by decide +kernel
private theorem b_118_4 : block 530 525 231 1220 118 64 80 = 58174681 := by decide +kernel
private theorem b_118_5 : block 530 525 231 1220 118 80 86 = 5752572 := by decide +kernel
private theorem row_118 : row 530 525 231 1220 118 = 707420171 := by
  rw [row_eq_block 530 525 231 1220 118]
  have h0 : block 530 525 231 1220 118 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 118 0 16 = 208588651 := advance (by decide) h0 b_118_0
  have h2 : block 530 525 231 1220 118 0 32 = 387797587 := advance (by decide) h1 b_118_1
  have h3 : block 530 525 231 1220 118 0 48 = 534756303 := advance (by decide) h2 b_118_2
  have h4 : block 530 525 231 1220 118 0 64 = 643492918 := advance (by decide) h3 b_118_3
  have h5 : block 530 525 231 1220 118 0 80 = 701667599 := advance (by decide) h4 b_118_4
  have h6 : block 530 525 231 1220 118 0 86 = 707420171 := advance (by decide) h5 b_118_5
  exact h6
private theorem b_119_0 : block 530 525 231 1220 119 0 16 = 206637783 := by decide +kernel
private theorem b_119_1 : block 530 525 231 1220 119 16 32 = 176699306 := by decide +kernel
private theorem b_119_2 : block 530 525 231 1220 119 32 48 = 143814899 := by decide +kernel
private theorem b_119_3 : block 530 525 231 1220 119 48 64 = 104573415 := by decide +kernel
private theorem b_119_4 : block 530 525 231 1220 119 64 80 = 52688473 := by decide +kernel
private theorem b_119_5 : block 530 525 231 1220 119 80 85 = 3449651 := by decide +kernel
private theorem row_119 : row 530 525 231 1220 119 = 687863527 := by
  rw [row_eq_block 530 525 231 1220 119]
  have h0 : block 530 525 231 1220 119 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 119 0 16 = 206637783 := advance (by decide) h0 b_119_0
  have h2 : block 530 525 231 1220 119 0 32 = 383337089 := advance (by decide) h1 b_119_1
  have h3 : block 530 525 231 1220 119 0 48 = 527151988 := advance (by decide) h2 b_119_2
  have h4 : block 530 525 231 1220 119 0 64 = 631725403 := advance (by decide) h3 b_119_3
  have h5 : block 530 525 231 1220 119 0 80 = 684413876 := advance (by decide) h4 b_119_4
  have h6 : block 530 525 231 1220 119 0 85 = 687863527 := advance (by decide) h5 b_119_5
  exact h6
private theorem b_120_0 : block 530 525 231 1220 120 0 16 = 204630275 := by decide +kernel
private theorem b_120_1 : block 530 525 231 1220 120 16 32 = 174122796 := by decide +kernel
private theorem b_120_2 : block 530 525 231 1220 120 32 48 = 140589375 := by decide +kernel
private theorem b_120_3 : block 530 525 231 1220 120 48 64 = 100302631 := by decide +kernel
private theorem b_120_4 : block 530 525 231 1220 120 64 80 = 47074201 := by decide +kernel
private theorem b_120_5 : block 530 525 231 1220 120 80 83 = 1668568 := by decide +kernel
private theorem row_120 : row 530 525 231 1220 120 = 668387846 := by
  rw [row_eq_block 530 525 231 1220 120]
  have h0 : block 530 525 231 1220 120 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 120 0 16 = 204630275 := advance (by decide) h0 b_120_0
  have h2 : block 530 525 231 1220 120 0 32 = 378753071 := advance (by decide) h1 b_120_1
  have h3 : block 530 525 231 1220 120 0 48 = 519342446 := advance (by decide) h2 b_120_2
  have h4 : block 530 525 231 1220 120 0 64 = 619645077 := advance (by decide) h3 b_120_3
  have h5 : block 530 525 231 1220 120 0 80 = 666719278 := advance (by decide) h4 b_120_4
  have h6 : block 530 525 231 1220 120 0 83 = 668387846 := advance (by decide) h5 b_120_5
  exact h6
private theorem b_121_0 : block 530 525 231 1220 121 0 16 = 202564783 := by decide +kernel
private theorem b_121_1 : block 530 525 231 1220 121 16 32 = 171478062 := by decide +kernel
private theorem b_121_2 : block 530 525 231 1220 121 32 48 = 137275322 := by decide +kernel
private theorem b_121_3 : block 530 525 231 1220 121 48 64 = 95908839 := by decide +kernel
private theorem b_121_4 : block 530 525 231 1220 121 64 80 = 41314393 := by decide +kernel
private theorem b_121_5 : block 530 525 231 1220 121 80 82 = 560219 := by decide +kernel
private theorem row_121 : row 530 525 231 1220 121 = 649101618 := by
  rw [row_eq_block 530 525 231 1220 121]
  have h0 : block 530 525 231 1220 121 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 121 0 16 = 202564783 := advance (by decide) h0 b_121_0
  have h2 : block 530 525 231 1220 121 0 32 = 374042845 := advance (by decide) h1 b_121_1
  have h3 : block 530 525 231 1220 121 0 48 = 511318167 := advance (by decide) h2 b_121_2
  have h4 : block 530 525 231 1220 121 0 64 = 607227006 := advance (by decide) h3 b_121_3
  have h5 : block 530 525 231 1220 121 0 80 = 648541399 := advance (by decide) h4 b_121_4
  have h6 : block 530 525 231 1220 121 0 82 = 649101618 := advance (by decide) h5 b_121_5
  exact h6
private theorem b_122_0 : block 530 525 231 1220 122 0 16 = 200439963 := by decide +kernel
private theorem b_122_1 : block 530 525 231 1220 122 16 32 = 168763760 := by decide +kernel
private theorem b_122_2 : block 530 525 231 1220 122 32 48 = 133875329 := by decide +kernel
private theorem b_122_3 : block 530 525 231 1220 122 48 64 = 91403623 := by decide +kernel
private theorem b_122_4 : block 530 525 231 1220 122 64 80 = 35422681 := by decide +kernel
private theorem row_122 : row 530 525 231 1220 122 = 629905356 := by
  rw [row_eq_block 530 525 231 1220 122]
  have h0 : block 530 525 231 1220 122 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 122 0 16 = 200439963 := advance (by decide) h0 b_122_0
  have h2 : block 530 525 231 1220 122 0 32 = 369203723 := advance (by decide) h1 b_122_1
  have h3 : block 530 525 231 1220 122 0 48 = 503079052 := advance (by decide) h2 b_122_2
  have h4 : block 530 525 231 1220 122 0 64 = 594482675 := advance (by decide) h3 b_122_3
  have h5 : block 530 525 231 1220 122 0 80 = 629905356 := advance (by decide) h4 b_122_4
  exact h5
private theorem b_123_0 : block 530 525 231 1220 123 0 16 = 198254471 := by decide +kernel
private theorem b_123_1 : block 530 525 231 1220 123 16 32 = 165978546 := by decide +kernel
private theorem b_123_2 : block 530 525 231 1220 123 32 48 = 130381239 := by decide +kernel
private theorem b_123_3 : block 530 525 231 1220 123 48 64 = 86771175 := by decide +kernel
private theorem b_123_4 : block 530 525 231 1220 123 64 79 = 29523520 := by decide +kernel
private theorem row_123 : row 530 525 231 1220 123 = 610908951 := by
  rw [row_eq_block 530 525 231 1220 123]
  have h0 : block 530 525 231 1220 123 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 123 0 16 = 198254471 := advance (by decide) h0 b_123_0
  have h2 : block 530 525 231 1220 123 0 32 = 364233017 := advance (by decide) h1 b_123_1
  have h3 : block 530 525 231 1220 123 0 48 = 494614256 := advance (by decide) h2 b_123_2
  have h4 : block 530 525 231 1220 123 0 64 = 581385431 := advance (by decide) h3 b_123_3
  have h5 : block 530 525 231 1220 123 0 79 = 610908951 := advance (by decide) h4 b_123_4
  exact h5
private theorem b_124_0 : block 530 525 231 1220 124 0 16 = 196006963 := by decide +kernel
private theorem b_124_1 : block 530 525 231 1220 124 16 32 = 163121076 := by decide +kernel
private theorem b_124_2 : block 530 525 231 1220 124 32 48 = 126796850 := by decide +kernel
private theorem b_124_3 : block 530 525 231 1220 124 48 64 = 82023463 := by decide +kernel
private theorem b_124_4 : block 530 525 231 1220 124 64 77 = 24063757 := by decide +kernel
private theorem row_124 : row 530 525 231 1220 124 = 592012109 := by
  rw [row_eq_block 530 525 231 1220 124]
  have h0 : block 530 525 231 1220 124 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 124 0 16 = 196006963 := advance (by decide) h0 b_124_0
  have h2 : block 530 525 231 1220 124 0 32 = 359128039 := advance (by decide) h1 b_124_1
  have h3 : block 530 525 231 1220 124 0 48 = 485924889 := advance (by decide) h2 b_124_2
  have h4 : block 530 525 231 1220 124 0 64 = 567948352 := advance (by decide) h3 b_124_3
  have h5 : block 530 525 231 1220 124 0 77 = 592012109 := advance (by decide) h4 b_124_4
  exact h5
private theorem b_125_0 : block 530 525 231 1220 125 0 16 = 193696095 := by decide +kernel
private theorem b_125_1 : block 530 525 231 1220 125 16 32 = 160190006 := by decide +kernel
private theorem b_125_2 : block 530 525 231 1220 125 32 48 = 123112616 := by decide +kernel
private theorem b_125_3 : block 530 525 231 1220 125 48 64 = 77144295 := by decide +kernel
private theorem b_125_4 : block 530 525 231 1220 125 64 76 = 19183128 := by decide +kernel
private theorem row_125 : row 530 525 231 1220 125 = 573326140 := by
  rw [row_eq_block 530 525 231 1220 125]
  have h0 : block 530 525 231 1220 125 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 125 0 16 = 193696095 := advance (by decide) h0 b_125_0
  have h2 : block 530 525 231 1220 125 0 32 = 353886101 := advance (by decide) h1 b_125_1
  have h3 : block 530 525 231 1220 125 0 48 = 476998717 := advance (by decide) h2 b_125_2
  have h4 : block 530 525 231 1220 125 0 64 = 554143012 := advance (by decide) h3 b_125_3
  have h5 : block 530 525 231 1220 125 0 76 = 573326140 := advance (by decide) h4 b_125_4
  exact h5
private theorem b_126_0 : block 530 525 231 1220 126 0 16 = 191320523 := by decide +kernel
private theorem b_126_1 : block 530 525 231 1220 126 16 32 = 157183992 := by decide +kernel
private theorem b_126_2 : block 530 525 231 1220 126 32 48 = 119333598 := by decide +kernel
private theorem b_126_3 : block 530 525 231 1220 126 48 64 = 72146023 := by decide +kernel
private theorem b_126_4 : block 530 525 231 1220 126 64 74 = 14765789 := by decide +kernel
private theorem row_126 : row 530 525 231 1220 126 = 554749925 := by
  rw [row_eq_block 530 525 231 1220 126]
  have h0 : block 530 525 231 1220 126 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 126 0 16 = 191320523 := advance (by decide) h0 b_126_0
  have h2 : block 530 525 231 1220 126 0 32 = 348504515 := advance (by decide) h1 b_126_1
  have h3 : block 530 525 231 1220 126 0 48 = 467838113 := advance (by decide) h2 b_126_2
  have h4 : block 530 525 231 1220 126 0 64 = 539984136 := advance (by decide) h3 b_126_3
  have h5 : block 530 525 231 1220 126 0 74 = 554749925 := advance (by decide) h4 b_126_4
  exact h5

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (113 + r)) 14 = 9508925629 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 1 = 807194746 := advanceRow h0 row_113
  have h2 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 2 = 1594183500 := advanceRow h1 row_114
  have h3 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 3 = 2361128175 := advanceRow h2 row_115
  have h4 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 4 = 3108093510 := advanceRow h3 row_116
  have h5 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 5 = 3835249986 := advanceRow h4 row_117
  have h6 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 6 = 4542670157 := advanceRow h5 row_118
  have h7 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 7 = 5230533684 := advanceRow h6 row_119
  have h8 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 8 = 5898921530 := advanceRow h7 row_120
  have h9 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 9 = 6548023148 := advanceRow h8 row_121
  have h10 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 10 = 7177928504 := advanceRow h9 row_122
  have h11 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 11 = 7788837455 := advanceRow h10 row_123
  have h12 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 12 = 8380849564 := advanceRow h11 row_124
  have h13 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 13 = 8954175704 := advanceRow h12 row_125
  have h14 : sumTo (fun r => row 530 525 231 1220 (113 + r)) 14 = 9508925629 := advanceRow h13 row_126
  exact h14

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank53
