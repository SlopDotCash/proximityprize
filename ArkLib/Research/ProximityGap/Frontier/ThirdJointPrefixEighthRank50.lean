/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 91..96 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank50
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_91_0 : block 530 525 231 1220 91 0 16 = 244763143 := by decide +kernel
private theorem b_91_1 : block 530 525 231 1220 91 16 32 = 226599282 := by decide +kernel
private theorem b_91_2 : block 530 525 231 1220 91 32 48 = 207073607 := by decide +kernel
private theorem b_91_3 : block 530 525 231 1220 91 48 64 = 186069639 := by decide +kernel
private theorem b_91_4 : block 530 525 231 1220 91 64 80 = 162251353 := by decide +kernel
private theorem b_91_5 : block 530 525 231 1220 91 80 96 = 130245664 := by decide +kernel
private theorem b_91_6 : block 530 525 231 1220 91 96 112 = 86771175 := by decide +kernel
private theorem b_91_7 : block 530 525 231 1220 91 112 127 = 29523520 := by decide +kernel
private theorem row_91 : row 530 525 231 1220 91 = 1273297383 := by
  rw [row_eq_block 530 525 231 1220 91]
  have h0 : block 530 525 231 1220 91 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 91 0 16 = 244763143 := advance (by decide) h0 b_91_0
  have h2 : block 530 525 231 1220 91 0 32 = 471362425 := advance (by decide) h1 b_91_1
  have h3 : block 530 525 231 1220 91 0 48 = 678436032 := advance (by decide) h2 b_91_2
  have h4 : block 530 525 231 1220 91 0 64 = 864505671 := advance (by decide) h3 b_91_3
  have h5 : block 530 525 231 1220 91 0 80 = 1026757024 := advance (by decide) h4 b_91_4
  have h6 : block 530 525 231 1220 91 0 96 = 1157002688 := advance (by decide) h5 b_91_5
  have h7 : block 530 525 231 1220 91 0 112 = 1243773863 := advance (by decide) h6 b_91_6
  have h8 : block 530 525 231 1220 91 0 127 = 1273297383 := advance (by decide) h7 b_91_7
  exact h8
private theorem b_92_0 : block 530 525 231 1220 92 0 16 = 243833523 := by decide +kernel
private theorem b_92_1 : block 530 525 231 1220 92 16 32 = 225387380 := by decide +kernel
private theorem b_92_2 : block 530 525 231 1220 92 32 48 = 205524809 := by decide +kernel
private theorem b_92_3 : block 530 525 231 1220 92 48 64 = 184129048 := by decide +kernel
private theorem b_92_4 : block 530 525 231 1220 92 64 80 = 159674521 := by decide +kernel
private theorem b_92_5 : block 530 525 231 1220 92 80 96 = 126698080 := by decide +kernel
private theorem b_92_6 : block 530 525 231 1220 92 96 112 = 82023463 := by decide +kernel
private theorem b_92_7 : block 530 525 231 1220 92 112 125 = 24063757 := by decide +kernel
private theorem row_92 : row 530 525 231 1220 92 = 1251334581 := by
  rw [row_eq_block 530 525 231 1220 92]
  have h0 : block 530 525 231 1220 92 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 92 0 16 = 243833523 := advance (by decide) h0 b_92_0
  have h2 : block 530 525 231 1220 92 0 32 = 469220903 := advance (by decide) h1 b_92_1
  have h3 : block 530 525 231 1220 92 0 48 = 674745712 := advance (by decide) h2 b_92_2
  have h4 : block 530 525 231 1220 92 0 64 = 858874760 := advance (by decide) h3 b_92_3
  have h5 : block 530 525 231 1220 92 0 80 = 1018549281 := advance (by decide) h4 b_92_4
  have h6 : block 530 525 231 1220 92 0 96 = 1145247361 := advance (by decide) h5 b_92_5
  have h7 : block 530 525 231 1220 92 0 112 = 1227270824 := advance (by decide) h6 b_92_6
  have h8 : block 530 525 231 1220 92 0 125 = 1251334581 := advance (by decide) h7 b_92_7
  exact h8
private theorem b_93_0 : block 530 525 231 1220 93 0 16 = 242883551 := by decide +kernel
private theorem b_93_1 : block 530 525 231 1220 93 16 32 = 224144886 := by decide +kernel
private theorem b_93_2 : block 530 525 231 1220 93 32 48 = 203935179 := by decide +kernel
private theorem b_93_3 : block 530 525 231 1220 93 48 64 = 182135940 := by decide +kernel
private theorem b_93_4 : block 530 525 231 1220 93 64 80 = 157011289 := by decide +kernel
private theorem b_93_5 : block 530 525 231 1220 93 80 96 = 123041568 := by decide +kernel
private theorem b_93_6 : block 530 525 231 1220 93 96 112 = 77144295 := by decide +kernel
private theorem b_93_7 : block 530 525 231 1220 93 112 124 = 19183128 := by decide +kernel
private theorem row_93 : row 530 525 231 1220 93 = 1229479836 := by
  rw [row_eq_block 530 525 231 1220 93]
  have h0 : block 530 525 231 1220 93 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 93 0 16 = 242883551 := advance (by decide) h0 b_93_0
  have h2 : block 530 525 231 1220 93 0 32 = 467028437 := advance (by decide) h1 b_93_1
  have h3 : block 530 525 231 1220 93 0 48 = 670963616 := advance (by decide) h2 b_93_2
  have h4 : block 530 525 231 1220 93 0 64 = 853099556 := advance (by decide) h3 b_93_3
  have h5 : block 530 525 231 1220 93 0 80 = 1010110845 := advance (by decide) h4 b_93_4
  have h6 : block 530 525 231 1220 93 0 96 = 1133152413 := advance (by decide) h5 b_93_5
  have h7 : block 530 525 231 1220 93 0 112 = 1210296708 := advance (by decide) h6 b_93_6
  have h8 : block 530 525 231 1220 93 0 124 = 1229479836 := advance (by decide) h7 b_93_7
  exact h8
private theorem b_94_0 : block 530 525 231 1220 94 0 16 = 241911883 := by decide +kernel
private theorem b_94_1 : block 530 525 231 1220 94 16 32 = 222870456 := by decide +kernel
private theorem b_94_2 : block 530 525 231 1220 94 32 48 = 202303373 := by decide +kernel
private theorem b_94_3 : block 530 525 231 1220 94 48 64 = 180089200 := by decide +kernel
private theorem b_94_4 : block 530 525 231 1220 94 64 80 = 154269913 := by decide +kernel
private theorem b_94_5 : block 530 525 231 1220 94 80 96 = 119286432 := by decide +kernel
private theorem b_94_6 : block 530 525 231 1220 94 96 112 = 72146023 := by decide +kernel
private theorem b_94_7 : block 530 525 231 1220 94 112 122 = 14765789 := by decide +kernel
private theorem row_94 : row 530 525 231 1220 94 = 1207643069 := by
  rw [row_eq_block 530 525 231 1220 94]
  have h0 : block 530 525 231 1220 94 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 94 0 16 = 241911883 := advance (by decide) h0 b_94_0
  have h2 : block 530 525 231 1220 94 0 32 = 464782339 := advance (by decide) h1 b_94_1
  have h3 : block 530 525 231 1220 94 0 48 = 667085712 := advance (by decide) h2 b_94_2
  have h4 : block 530 525 231 1220 94 0 64 = 847174912 := advance (by decide) h3 b_94_3
  have h5 : block 530 525 231 1220 94 0 80 = 1001444825 := advance (by decide) h4 b_94_4
  have h6 : block 530 525 231 1220 94 0 96 = 1120731257 := advance (by decide) h5 b_94_5
  have h7 : block 530 525 231 1220 94 0 112 = 1192877280 := advance (by decide) h6 b_94_6
  have h8 : block 530 525 231 1220 94 0 122 = 1207643069 := advance (by decide) h7 b_94_7
  exact h8
private theorem b_95_0 : block 530 525 231 1220 95 0 16 = 240917175 := by decide +kernel
private theorem b_95_1 : block 530 525 231 1220 95 16 32 = 221562746 := by decide +kernel
private theorem b_95_2 : block 530 525 231 1220 95 32 48 = 200628047 := by decide +kernel
private theorem b_95_3 : block 530 525 231 1220 95 48 64 = 177985359 := by decide +kernel
private theorem b_95_4 : block 530 525 231 1220 95 64 80 = 151437913 := by decide +kernel
private theorem b_95_5 : block 530 525 231 1220 95 80 96 = 115418144 := by decide +kernel
private theorem b_95_6 : block 530 525 231 1220 95 96 112 = 67012071 := by decide +kernel
private theorem b_95_7 : block 530 525 231 1220 95 112 121 = 10954740 := by decide +kernel
private theorem row_95 : row 530 525 231 1220 95 = 1185916195 := by
  rw [row_eq_block 530 525 231 1220 95]
  have h0 : block 530 525 231 1220 95 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 95 0 16 = 240917175 := advance (by decide) h0 b_95_0
  have h2 : block 530 525 231 1220 95 0 32 = 462479921 := advance (by decide) h1 b_95_1
  have h3 : block 530 525 231 1220 95 0 48 = 663107968 := advance (by decide) h2 b_95_2
  have h4 : block 530 525 231 1220 95 0 64 = 841093327 := advance (by decide) h3 b_95_3
  have h5 : block 530 525 231 1220 95 0 80 = 992531240 := advance (by decide) h4 b_95_4
  have h6 : block 530 525 231 1220 95 0 96 = 1107949384 := advance (by decide) h5 b_95_5
  have h7 : block 530 525 231 1220 95 0 112 = 1174961455 := advance (by decide) h6 b_95_6
  have h8 : block 530 525 231 1220 95 0 121 = 1185916195 := advance (by decide) h7 b_95_7
  exact h8
private theorem b_96_0 : block 530 525 231 1220 96 0 16 = 239898083 := by decide +kernel
private theorem b_96_1 : block 530 525 231 1220 96 16 32 = 220220412 := by decide +kernel
private theorem b_96_2 : block 530 525 231 1220 96 32 48 = 198907857 := by decide +kernel
private theorem b_96_3 : block 530 525 231 1220 96 48 64 = 175824139 := by decide +kernel
private theorem b_96_4 : block 530 525 231 1220 96 64 80 = 148523929 := by decide +kernel
private theorem b_96_5 : block 530 525 231 1220 96 80 96 = 111447392 := by decide +kernel
private theorem b_96_6 : block 530 525 231 1220 96 96 112 = 61755175 := by decide +kernel
private theorem b_96_7 : block 530 525 231 1220 96 112 119 = 7631593 := by decide +kernel
private theorem row_96 : row 530 525 231 1220 96 = 1164208580 := by
  rw [row_eq_block 530 525 231 1220 96]
  have h0 : block 530 525 231 1220 96 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 96 0 16 = 239898083 := advance (by decide) h0 b_96_0
  have h2 : block 530 525 231 1220 96 0 32 = 460118495 := advance (by decide) h1 b_96_1
  have h3 : block 530 525 231 1220 96 0 48 = 659026352 := advance (by decide) h2 b_96_2
  have h4 : block 530 525 231 1220 96 0 64 = 834850491 := advance (by decide) h3 b_96_3
  have h5 : block 530 525 231 1220 96 0 80 = 983374420 := advance (by decide) h4 b_96_4
  have h6 : block 530 525 231 1220 96 0 96 = 1094821812 := advance (by decide) h5 b_96_5
  have h7 : block 530 525 231 1220 96 0 112 = 1156576987 := advance (by decide) h6 b_96_6
  have h8 : block 530 525 231 1220 96 0 119 = 1164208580 := advance (by decide) h7 b_96_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (91 + r)) 6 = 7311879644 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 1 = 1273297383 := advanceRow h0 row_91
  have h2 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 2 = 2524631964 := advanceRow h1 row_92
  have h3 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 3 = 3754111800 := advanceRow h2 row_93
  have h4 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 4 = 4961754869 := advanceRow h3 row_94
  have h5 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 5 = 6147671064 := advanceRow h4 row_95
  have h6 : sumTo (fun r => row 530 525 231 1220 (91 + r)) 6 = 7311879644 := advanceRow h5 row_96
  exact h6

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank50
