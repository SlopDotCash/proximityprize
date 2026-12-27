/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 97..103 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank51
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_97_0 : block 530 525 231 1220 97 0 16 = 238853263 := by decide +kernel
private theorem b_97_1 : block 530 525 231 1220 97 16 32 = 218842110 := by decide +kernel
private theorem b_97_2 : block 530 525 231 1220 97 32 48 = 197141459 := by decide +kernel
private theorem b_97_3 : block 530 525 231 1220 97 48 64 = 173601054 := by decide +kernel
private theorem b_97_4 : block 530 525 231 1220 97 64 80 = 145515097 := by decide +kernel
private theorem b_97_5 : block 530 525 231 1220 97 80 96 = 107359264 := by decide +kernel
private theorem b_97_6 : block 530 525 231 1220 97 96 112 = 56358375 := by decide +kernel
private theorem b_97_7 : block 530 525 231 1220 97 112 118 = 4942684 := by decide +kernel
private theorem row_97 : row 530 525 231 1220 97 = 1142613306 := by
  rw [row_eq_block 530 525 231 1220 97]
  have h0 : block 530 525 231 1220 97 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 97 0 16 = 238853263 := advance (by decide) h0 b_97_0
  have h2 : block 530 525 231 1220 97 0 32 = 457695373 := advance (by decide) h1 b_97_1
  have h3 : block 530 525 231 1220 97 0 48 = 654836832 := advance (by decide) h2 b_97_2
  have h4 : block 530 525 231 1220 97 0 64 = 828437886 := advance (by decide) h3 b_97_3
  have h5 : block 530 525 231 1220 97 0 80 = 973952983 := advance (by decide) h4 b_97_4
  have h6 : block 530 525 231 1220 97 0 96 = 1081312247 := advance (by decide) h5 b_97_5
  have h7 : block 530 525 231 1220 97 0 112 = 1137670622 := advance (by decide) h6 b_97_6
  have h8 : block 530 525 231 1220 97 0 118 = 1142613306 := advance (by decide) h7 b_97_7
  exact h8
private theorem b_98_0 : block 530 525 231 1220 98 0 16 = 237781371 := by decide +kernel
private theorem b_98_1 : block 530 525 231 1220 98 16 32 = 217426496 := by decide +kernel
private theorem b_98_2 : block 530 525 231 1220 98 32 48 = 195327509 := by decide +kernel
private theorem b_98_3 : block 530 525 231 1220 98 48 64 = 171316717 := by decide +kernel
private theorem b_98_4 : block 530 525 231 1220 98 64 80 = 142420441 := by decide +kernel
private theorem b_98_5 : block 530 525 231 1220 98 80 96 = 103164832 := by decide +kernel
private theorem b_98_6 : block 530 525 231 1220 98 96 112 = 50834791 := by decide +kernel
private theorem b_98_7 : block 530 525 231 1220 98 112 116 = 2767009 := by decide +kernel
private theorem row_98 : row 530 525 231 1220 98 = 1121039166 := by
  rw [row_eq_block 530 525 231 1220 98]
  have h0 : block 530 525 231 1220 98 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 98 0 16 = 237781371 := advance (by decide) h0 b_98_0
  have h2 : block 530 525 231 1220 98 0 32 = 455207867 := advance (by decide) h1 b_98_1
  have h3 : block 530 525 231 1220 98 0 48 = 650535376 := advance (by decide) h2 b_98_2
  have h4 : block 530 525 231 1220 98 0 64 = 821852093 := advance (by decide) h3 b_98_3
  have h5 : block 530 525 231 1220 98 0 80 = 964272534 := advance (by decide) h4 b_98_4
  have h6 : block 530 525 231 1220 98 0 96 = 1067437366 := advance (by decide) h5 b_98_5
  have h7 : block 530 525 231 1220 98 0 112 = 1118272157 := advance (by decide) h6 b_98_6
  have h8 : block 530 525 231 1220 98 0 116 = 1121039166 := advance (by decide) h7 b_98_7
  exact h8
private theorem b_99_0 : block 530 525 231 1220 99 0 16 = 236681063 := by decide +kernel
private theorem b_99_1 : block 530 525 231 1220 99 16 32 = 215972226 := by decide +kernel
private theorem b_99_2 : block 530 525 231 1220 99 32 48 = 193464663 := by decide +kernel
private theorem b_99_3 : block 530 525 231 1220 99 48 64 = 168965571 := by decide +kernel
private theorem b_99_4 : block 530 525 231 1220 99 64 80 = 139226713 := by decide +kernel
private theorem b_99_5 : block 530 525 231 1220 99 80 96 = 98848800 := by decide +kernel
private theorem b_99_6 : block 530 525 231 1220 99 96 112 = 45167079 := by decide +kernel
private theorem b_99_7 : block 530 525 231 1220 99 112 115 = 1254312 := by decide +kernel
private theorem row_99 : row 530 525 231 1220 99 = 1099580427 := by
  rw [row_eq_block 530 525 231 1220 99]
  have h0 : block 530 525 231 1220 99 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 99 0 16 = 236681063 := advance (by decide) h0 b_99_0
  have h2 : block 530 525 231 1220 99 0 32 = 452653289 := advance (by decide) h1 b_99_1
  have h3 : block 530 525 231 1220 99 0 48 = 646117952 := advance (by decide) h2 b_99_2
  have h4 : block 530 525 231 1220 99 0 64 = 815083523 := advance (by decide) h3 b_99_3
  have h5 : block 530 525 231 1220 99 0 80 = 954310236 := advance (by decide) h4 b_99_4
  have h6 : block 530 525 231 1220 99 0 96 = 1053159036 := advance (by decide) h5 b_99_5
  have h7 : block 530 525 231 1220 99 0 112 = 1098326115 := advance (by decide) h6 b_99_6
  have h8 : block 530 525 231 1220 99 0 115 = 1099580427 := advance (by decide) h7 b_99_7
  exact h8
private theorem b_100_0 : block 530 525 231 1220 100 0 16 = 235550995 := by decide +kernel
private theorem b_100_1 : block 530 525 231 1220 100 16 32 = 214477956 := by decide +kernel
private theorem b_100_2 : block 530 525 231 1220 100 32 48 = 191551577 := by decide +kernel
private theorem b_100_3 : block 530 525 231 1220 100 48 64 = 166549174 := by decide +kernel
private theorem b_100_4 : block 530 525 231 1220 100 64 80 = 135943321 := by decide +kernel
private theorem b_100_5 : block 530 525 231 1220 100 80 96 = 94422624 := by decide +kernel
private theorem b_100_6 : block 530 525 231 1220 100 96 112 = 39368743 := by decide +kernel
private theorem b_100_7 : block 530 525 231 1220 100 112 113 = 280901 := by decide +kernel
private theorem row_100 : row 530 525 231 1220 100 = 1078145291 := by
  rw [row_eq_block 530 525 231 1220 100]
  have h0 : block 530 525 231 1220 100 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 100 0 16 = 235550995 := advance (by decide) h0 b_100_0
  have h2 : block 530 525 231 1220 100 0 32 = 450028951 := advance (by decide) h1 b_100_1
  have h3 : block 530 525 231 1220 100 0 48 = 641580528 := advance (by decide) h2 b_100_2
  have h4 : block 530 525 231 1220 100 0 64 = 808129702 := advance (by decide) h3 b_100_3
  have h5 : block 530 525 231 1220 100 0 80 = 944073023 := advance (by decide) h4 b_100_4
  have h6 : block 530 525 231 1220 100 0 96 = 1038495647 := advance (by decide) h5 b_100_5
  have h7 : block 530 525 231 1220 100 0 112 = 1077864390 := advance (by decide) h6 b_100_6
  have h8 : block 530 525 231 1220 100 0 113 = 1078145291 := advance (by decide) h7 b_100_7
  exact h8
private theorem b_101_0 : block 530 525 231 1220 101 0 16 = 234389823 := by decide +kernel
private theorem b_101_1 : block 530 525 231 1220 101 16 32 = 212942342 := by decide +kernel
private theorem b_101_2 : block 530 525 231 1220 101 32 48 = 189586907 := by decide +kernel
private theorem b_101_3 : block 530 525 231 1220 101 48 64 = 164060844 := by decide +kernel
private theorem b_101_4 : block 530 525 231 1220 101 64 80 = 132556633 := by decide +kernel
private theorem b_101_5 : block 530 525 231 1220 101 80 96 = 89870624 := by decide +kernel
private theorem b_101_6 : block 530 525 231 1220 101 96 112 = 33422055 := by decide +kernel
private theorem row_101 : row 530 525 231 1220 101 = 1056829228 := by
  rw [row_eq_block 530 525 231 1220 101]
  have h0 : block 530 525 231 1220 101 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 101 0 16 = 234389823 := advance (by decide) h0 b_101_0
  have h2 : block 530 525 231 1220 101 0 32 = 447332165 := advance (by decide) h1 b_101_1
  have h3 : block 530 525 231 1220 101 0 48 = 636919072 := advance (by decide) h2 b_101_2
  have h4 : block 530 525 231 1220 101 0 64 = 800979916 := advance (by decide) h3 b_101_3
  have h5 : block 530 525 231 1220 101 0 80 = 933536549 := advance (by decide) h4 b_101_4
  have h6 : block 530 525 231 1220 101 0 96 = 1023407173 := advance (by decide) h5 b_101_5
  have h7 : block 530 525 231 1220 101 0 112 = 1056829228 := advance (by decide) h6 b_101_6
  exact h7
private theorem b_102_0 : block 530 525 231 1220 102 0 16 = 233196203 := by decide +kernel
private theorem b_102_1 : block 530 525 231 1220 102 16 32 = 211364040 := by decide +kernel
private theorem b_102_2 : block 530 525 231 1220 102 32 48 = 187569309 := by decide +kernel
private theorem b_102_3 : block 530 525 231 1220 102 48 64 = 161503138 := by decide +kernel
private theorem b_102_4 : block 530 525 231 1220 102 64 80 = 129076441 := by decide +kernel
private theorem b_102_5 : block 530 525 231 1220 102 80 96 = 85204640 := by decide +kernel
private theorem b_102_6 : block 530 525 231 1220 102 96 110 = 27626060 := by decide +kernel
private theorem row_102 : row 530 525 231 1220 102 = 1035539831 := by
  rw [row_eq_block 530 525 231 1220 102]
  have h0 : block 530 525 231 1220 102 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 102 0 16 = 233196203 := advance (by decide) h0 b_102_0
  have h2 : block 530 525 231 1220 102 0 32 = 444560243 := advance (by decide) h1 b_102_1
  have h3 : block 530 525 231 1220 102 0 48 = 632129552 := advance (by decide) h2 b_102_2
  have h4 : block 530 525 231 1220 102 0 64 = 793632690 := advance (by decide) h3 b_102_3
  have h5 : block 530 525 231 1220 102 0 80 = 922709131 := advance (by decide) h4 b_102_4
  have h6 : block 530 525 231 1220 102 0 96 = 1007913771 := advance (by decide) h5 b_102_5
  have h7 : block 530 525 231 1220 102 0 110 = 1035539831 := advance (by decide) h6 b_102_6
  exact h7
private theorem b_103_0 : block 530 525 231 1220 103 0 16 = 231968791 := by decide +kernel
private theorem b_103_1 : block 530 525 231 1220 103 16 32 = 209741706 := by decide +kernel
private theorem b_103_2 : block 530 525 231 1220 103 32 48 = 185497439 := by decide +kernel
private theorem b_103_3 : block 530 525 231 1220 103 48 64 = 158868195 := by decide +kernel
private theorem b_103_4 : block 530 525 231 1220 103 64 80 = 125488729 := by decide +kernel
private theorem b_103_5 : block 530 525 231 1220 103 80 96 = 80408608 := by decide +kernel
private theorem b_103_6 : block 530 525 231 1220 103 96 109 = 22400323 := by decide +kernel
private theorem row_103 : row 530 525 231 1220 103 = 1014373791 := by
  rw [row_eq_block 530 525 231 1220 103]
  have h0 : block 530 525 231 1220 103 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 103 0 16 = 231968791 := advance (by decide) h0 b_103_0
  have h2 : block 530 525 231 1220 103 0 32 = 441710497 := advance (by decide) h1 b_103_1
  have h3 : block 530 525 231 1220 103 0 48 = 627207936 := advance (by decide) h2 b_103_2
  have h4 : block 530 525 231 1220 103 0 64 = 786076131 := advance (by decide) h3 b_103_3
  have h5 : block 530 525 231 1220 103 0 80 = 911564860 := advance (by decide) h4 b_103_4
  have h6 : block 530 525 231 1220 103 0 96 = 991973468 := advance (by decide) h5 b_103_5
  have h7 : block 530 525 231 1220 103 0 109 = 1014373791 := advance (by decide) h6 b_103_6
  exact h7

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (97 + r)) 7 = 7548121040 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 1 = 1142613306 := advanceRow h0 row_97
  have h2 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 2 = 2263652472 := advanceRow h1 row_98
  have h3 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 3 = 3363232899 := advanceRow h2 row_99
  have h4 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 4 = 4441378190 := advanceRow h3 row_100
  have h5 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 5 = 5498207418 := advanceRow h4 row_101
  have h6 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 6 = 6533747249 := advanceRow h5 row_102
  have h7 : sumTo (fun r => row 530 525 231 1220 (97 + r)) 7 = 7548121040 := advanceRow h6 row_103
  exact h7

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank51
