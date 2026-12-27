/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 81..90 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank29
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_81_0 : block 541 437 194 943 81 0 16 = 233917120 := by decide +kernel
private theorem b_81_1 : block 541 437 194 943 81 16 32 = 206805397 := by decide +kernel
private theorem b_81_2 : block 541 437 194 943 81 32 48 = 177155859 := by decide +kernel
private theorem b_81_3 : block 541 437 194 943 81 48 64 = 143736402 := by decide +kernel
private theorem b_81_4 : block 541 437 194 943 81 64 80 = 100337087 := by decide +kernel
private theorem b_81_5 : block 541 437 194 943 81 80 96 = 43120945 := by decide +kernel
private theorem b_81_6 : block 541 437 194 943 81 96 98 = 583748 := by decide +kernel
private theorem row_81 : row 541 437 194 943 81 = 905656558 := by
  rw [row_eq_block 541 437 194 943 81]
  have h0 : block 541 437 194 943 81 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 81 0 16 = 233917120 := advance (by decide) h0 b_81_0
  have h2 : block 541 437 194 943 81 0 32 = 440722517 := advance (by decide) h1 b_81_1
  have h3 : block 541 437 194 943 81 0 48 = 617878376 := advance (by decide) h2 b_81_2
  have h4 : block 541 437 194 943 81 0 64 = 761614778 := advance (by decide) h3 b_81_3
  have h5 : block 541 437 194 943 81 0 80 = 861951865 := advance (by decide) h4 b_81_4
  have h6 : block 541 437 194 943 81 0 96 = 905072810 := advance (by decide) h5 b_81_5
  have h7 : block 541 437 194 943 81 0 98 = 905656558 := advance (by decide) h6 b_81_6
  exact h7
private theorem b_82_0 : block 541 437 194 943 82 0 16 = 232231938 := by decide +kernel
private theorem b_82_1 : block 541 437 194 943 82 16 32 = 204617431 := by decide +kernel
private theorem b_82_2 : block 541 437 194 943 82 32 48 = 174410495 := by decide +kernel
private theorem b_82_3 : block 541 437 194 943 82 48 64 = 140191368 := by decide +kernel
private theorem b_82_4 : block 541 437 194 943 82 64 80 = 95601487 := by decide +kernel
private theorem b_82_5 : block 541 437 194 943 82 80 96 = 36965057 := by decide +kernel
private theorem row_82 : row 541 437 194 943 82 = 884017776 := by
  rw [row_eq_block 541 437 194 943 82]
  have h0 : block 541 437 194 943 82 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 82 0 16 = 232231938 := advance (by decide) h0 b_82_0
  have h2 : block 541 437 194 943 82 0 32 = 436849369 := advance (by decide) h1 b_82_1
  have h3 : block 541 437 194 943 82 0 48 = 611259864 := advance (by decide) h2 b_82_2
  have h4 : block 541 437 194 943 82 0 64 = 751451232 := advance (by decide) h3 b_82_3
  have h5 : block 541 437 194 943 82 0 80 = 847052719 := advance (by decide) h4 b_82_4
  have h6 : block 541 437 194 943 82 0 96 = 884017776 := advance (by decide) h5 b_82_5
  exact h6
private theorem b_83_0 : block 541 437 194 943 83 0 16 = 230497780 := by decide +kernel
private theorem b_83_1 : block 541 437 194 943 83 16 32 = 202370249 := by decide +kernel
private theorem b_83_2 : block 541 437 194 943 83 32 48 = 171595675 := by decide +kernel
private theorem b_83_3 : block 541 437 194 943 83 48 64 = 136538632 := by decide +kernel
private theorem b_83_4 : block 541 437 194 943 83 64 80 = 90735311 := by decide +kernel
private theorem b_83_5 : block 541 437 194 943 83 80 95 = 30804305 := by decide +kernel
private theorem row_83 : row 541 437 194 943 83 = 862541952 := by
  rw [row_eq_block 541 437 194 943 83]
  have h0 : block 541 437 194 943 83 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 83 0 16 = 230497780 := advance (by decide) h0 b_83_0
  have h2 : block 541 437 194 943 83 0 32 = 432868029 := advance (by decide) h1 b_83_1
  have h3 : block 541 437 194 943 83 0 48 = 604463704 := advance (by decide) h2 b_83_2
  have h4 : block 541 437 194 943 83 0 64 = 741002336 := advance (by decide) h3 b_83_3
  have h5 : block 541 437 194 943 83 0 80 = 831737647 := advance (by decide) h4 b_83_4
  have h6 : block 541 437 194 943 83 0 95 = 862541952 := advance (by decide) h5 b_83_5
  exact h6
private theorem b_84_0 : block 541 437 194 943 84 0 16 = 228713302 := by decide +kernel
private theorem b_84_1 : block 541 437 194 943 84 16 32 = 200062507 := by decide +kernel
private theorem b_84_2 : block 541 437 194 943 84 32 48 = 168709697 := by decide +kernel
private theorem b_84_3 : block 541 437 194 943 84 48 64 = 132788120 := by decide +kernel
private theorem b_84_4 : block 541 437 194 943 84 64 80 = 85750879 := by decide +kernel
private theorem b_84_5 : block 541 437 194 943 84 80 93 = 25103796 := by decide +kernel
private theorem row_84 : row 541 437 194 943 84 = 841128301 := by
  rw [row_eq_block 541 437 194 943 84]
  have h0 : block 541 437 194 943 84 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 84 0 16 = 228713302 := advance (by decide) h0 b_84_0
  have h2 : block 541 437 194 943 84 0 32 = 428775809 := advance (by decide) h1 b_84_1
  have h3 : block 541 437 194 943 84 0 48 = 597485506 := advance (by decide) h2 b_84_2
  have h4 : block 541 437 194 943 84 0 64 = 730273626 := advance (by decide) h3 b_84_3
  have h5 : block 541 437 194 943 84 0 80 = 816024505 := advance (by decide) h4 b_84_4
  have h6 : block 541 437 194 943 84 0 93 = 841128301 := advance (by decide) h5 b_84_5
  exact h6
private theorem b_85_0 : block 541 437 194 943 85 0 16 = 226877160 := by decide +kernel
private theorem b_85_1 : block 541 437 194 943 85 16 32 = 197692861 := by decide +kernel
private theorem b_85_2 : block 541 437 194 943 85 32 48 = 165749755 := by decide +kernel
private theorem b_85_3 : block 541 437 194 943 85 48 64 = 128925336 := by decide +kernel
private theorem b_85_4 : block 541 437 194 943 85 64 80 = 80631647 := by decide +kernel
private theorem b_85_5 : block 541 437 194 943 85 80 92 = 20009162 := by decide +kernel
private theorem row_85 : row 541 437 194 943 85 = 819885921 := by
  rw [row_eq_block 541 437 194 943 85]
  have h0 : block 541 437 194 943 85 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 85 0 16 = 226877160 := advance (by decide) h0 b_85_0
  have h2 : block 541 437 194 943 85 0 32 = 424570021 := advance (by decide) h1 b_85_1
  have h3 : block 541 437 194 943 85 0 48 = 590319776 := advance (by decide) h2 b_85_2
  have h4 : block 541 437 194 943 85 0 64 = 719245112 := advance (by decide) h3 b_85_3
  have h5 : block 541 437 194 943 85 0 80 = 799876759 := advance (by decide) h4 b_85_4
  have h6 : block 541 437 194 943 85 0 92 = 819885921 := advance (by decide) h5 b_85_5
  exact h6
private theorem b_86_0 : block 541 437 194 943 86 0 16 = 224988010 := by decide +kernel
private theorem b_86_1 : block 541 437 194 943 86 16 32 = 195259967 := by decide +kernel
private theorem b_86_2 : block 541 437 194 943 86 32 48 = 162714809 := by decide +kernel
private theorem b_86_3 : block 541 437 194 943 86 48 64 = 124960936 := by decide +kernel
private theorem b_86_4 : block 541 437 194 943 86 64 80 = 75390319 := by decide +kernel
private theorem b_86_5 : block 541 437 194 943 86 80 90 = 15399224 := by decide +kernel
private theorem row_86 : row 541 437 194 943 86 = 798713265 := by
  rw [row_eq_block 541 437 194 943 86]
  have h0 : block 541 437 194 943 86 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 86 0 16 = 224988010 := advance (by decide) h0 b_86_0
  have h2 : block 541 437 194 943 86 0 32 = 420247977 := advance (by decide) h1 b_86_1
  have h3 : block 541 437 194 943 86 0 48 = 582962786 := advance (by decide) h2 b_86_2
  have h4 : block 541 437 194 943 86 0 64 = 707923722 := advance (by decide) h3 b_86_3
  have h5 : block 541 437 194 943 86 0 80 = 783314041 := advance (by decide) h4 b_86_4
  have h6 : block 541 437 194 943 86 0 90 = 798713265 := advance (by decide) h5 b_86_5
  exact h6
private theorem b_87_0 : block 541 437 194 943 87 0 16 = 223044508 := by decide +kernel
private theorem b_87_1 : block 541 437 194 943 87 16 32 = 192762481 := by decide +kernel
private theorem b_87_2 : block 541 437 194 943 87 32 48 = 159600865 := by decide +kernel
private theorem b_87_3 : block 541 437 194 943 87 48 64 = 120880040 := by decide +kernel
private theorem b_87_4 : block 541 437 194 943 87 64 80 = 70009967 := by decide +kernel
private theorem b_87_5 : block 541 437 194 943 87 80 89 = 11422944 := by decide +kernel
private theorem row_87 : row 541 437 194 943 87 = 777720805 := by
  rw [row_eq_block 541 437 194 943 87]
  have h0 : block 541 437 194 943 87 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 87 0 16 = 223044508 := advance (by decide) h0 b_87_0
  have h2 : block 541 437 194 943 87 0 32 = 415806989 := advance (by decide) h1 b_87_1
  have h3 : block 541 437 194 943 87 0 48 = 575407854 := advance (by decide) h2 b_87_2
  have h4 : block 541 437 194 943 87 0 64 = 696287894 := advance (by decide) h3 b_87_3
  have h5 : block 541 437 194 943 87 0 80 = 766297861 := advance (by decide) h4 b_87_4
  have h6 : block 541 437 194 943 87 0 89 = 777720805 := advance (by decide) h5 b_87_5
  exact h6
private theorem b_88_0 : block 541 437 194 943 88 0 16 = 221045310 := by decide +kernel
private theorem b_88_1 : block 541 437 194 943 88 16 32 = 190199059 := by decide +kernel
private theorem b_88_2 : block 541 437 194 943 88 32 48 = 156407945 := by decide +kernel
private theorem b_88_3 : block 541 437 194 943 88 48 64 = 116693688 := by decide +kernel
private theorem b_88_4 : block 541 437 194 943 88 64 80 = 64503679 := by decide +kernel
private theorem b_88_5 : block 541 437 194 943 88 80 87 = 7956533 := by decide +kernel
private theorem row_88 : row 541 437 194 943 88 = 756806214 := by
  rw [row_eq_block 541 437 194 943 88]
  have h0 : block 541 437 194 943 88 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 88 0 16 = 221045310 := advance (by decide) h0 b_88_0
  have h2 : block 541 437 194 943 88 0 32 = 411244369 := advance (by decide) h1 b_88_1
  have h3 : block 541 437 194 943 88 0 48 = 567652314 := advance (by decide) h2 b_88_2
  have h4 : block 541 437 194 943 88 0 64 = 684346002 := advance (by decide) h3 b_88_3
  have h5 : block 541 437 194 943 88 0 80 = 748849681 := advance (by decide) h4 b_88_4
  have h6 : block 541 437 194 943 88 0 87 = 756806214 := advance (by decide) h5 b_88_5
  exact h6
private theorem b_89_0 : block 541 437 194 943 89 0 16 = 218989072 := by decide +kernel
private theorem b_89_1 : block 541 437 194 943 89 16 32 = 187568357 := by decide +kernel
private theorem b_89_2 : block 541 437 194 943 89 32 48 = 153130813 := by decide +kernel
private theorem b_89_3 : block 541 437 194 943 89 48 64 = 112386616 := by decide +kernel
private theorem b_89_4 : block 541 437 194 943 89 64 80 = 58854143 := by decide +kernel
private theorem b_89_5 : block 541 437 194 943 89 80 86 = 5152355 := by decide +kernel
private theorem row_89 : row 541 437 194 943 89 = 736081356 := by
  rw [row_eq_block 541 437 194 943 89]
  have h0 : block 541 437 194 943 89 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 89 0 16 = 218989072 := advance (by decide) h0 b_89_0
  have h2 : block 541 437 194 943 89 0 32 = 406557429 := advance (by decide) h1 b_89_1
  have h3 : block 541 437 194 943 89 0 48 = 559688242 := advance (by decide) h2 b_89_2
  have h4 : block 541 437 194 943 89 0 64 = 672074858 := advance (by decide) h3 b_89_3
  have h5 : block 541 437 194 943 89 0 80 = 730929001 := advance (by decide) h4 b_89_4
  have h6 : block 541 437 194 943 89 0 86 = 736081356 := advance (by decide) h5 b_89_5
  exact h6
private theorem b_90_0 : block 541 437 194 943 90 0 16 = 216874450 := by decide +kernel
private theorem b_90_1 : block 541 437 194 943 90 16 32 = 184869031 := by decide +kernel
private theorem b_90_2 : block 541 437 194 943 90 32 48 = 149770607 := by decide +kernel
private theorem b_90_3 : block 541 437 194 943 90 48 64 = 107970248 := by decide +kernel
private theorem b_90_4 : block 541 437 194 943 90 64 80 = 53074831 := by decide +kernel
private theorem b_90_5 : block 541 437 194 943 90 80 84 = 2883939 := by decide +kernel
private theorem row_90 : row 541 437 194 943 90 = 715443106 := by
  rw [row_eq_block 541 437 194 943 90]
  have h0 : block 541 437 194 943 90 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 90 0 16 = 216874450 := advance (by decide) h0 b_90_0
  have h2 : block 541 437 194 943 90 0 32 = 401743481 := advance (by decide) h1 b_90_1
  have h3 : block 541 437 194 943 90 0 48 = 551514088 := advance (by decide) h2 b_90_2
  have h4 : block 541 437 194 943 90 0 64 = 659484336 := advance (by decide) h3 b_90_3
  have h5 : block 541 437 194 943 90 0 80 = 712559167 := advance (by decide) h4 b_90_4
  have h6 : block 541 437 194 943 90 0 84 = 715443106 := advance (by decide) h5 b_90_5
  exact h6

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (81 + r)) 10 = 8097995254 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (81 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (81 + r)) 1 = 905656558 := advanceRow h0 row_81
  have h2 : sumTo (fun r => row 541 437 194 943 (81 + r)) 2 = 1789674334 := advanceRow h1 row_82
  have h3 : sumTo (fun r => row 541 437 194 943 (81 + r)) 3 = 2652216286 := advanceRow h2 row_83
  have h4 : sumTo (fun r => row 541 437 194 943 (81 + r)) 4 = 3493344587 := advanceRow h3 row_84
  have h5 : sumTo (fun r => row 541 437 194 943 (81 + r)) 5 = 4313230508 := advanceRow h4 row_85
  have h6 : sumTo (fun r => row 541 437 194 943 (81 + r)) 6 = 5111943773 := advanceRow h5 row_86
  have h7 : sumTo (fun r => row 541 437 194 943 (81 + r)) 7 = 5889664578 := advanceRow h6 row_87
  have h8 : sumTo (fun r => row 541 437 194 943 (81 + r)) 8 = 6646470792 := advanceRow h7 row_88
  have h9 : sumTo (fun r => row 541 437 194 943 (81 + r)) 9 = 7382552148 := advanceRow h8 row_89
  have h10 : sumTo (fun r => row 541 437 194 943 (81 + r)) 10 = 8097995254 := advanceRow h9 row_90
  exact h10

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank29
