/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 57..61 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank25
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_57_0 : block 541 437 194 943 57 0 16 = 263163088 := by decide +kernel
private theorem b_57_1 : block 541 437 194 943 57 16 32 = 245046181 := by decide +kernel
private theorem b_57_2 : block 541 437 194 943 57 32 48 = 225702195 := by decide +kernel
private theorem b_57_3 : block 541 437 194 943 57 48 64 = 205014928 := by decide +kernel
private theorem b_57_4 : block 541 437 194 943 57 64 80 = 182288209 := by decide +kernel
private theorem b_57_5 : block 541 437 194 943 57 80 96 = 152713585 := by decide +kernel
private theorem b_57_6 : block 541 437 194 943 57 96 112 = 112386616 := by decide +kernel
private theorem b_57_7 : block 541 437 194 943 57 112 128 = 58854143 := by decide +kernel
private theorem b_57_8 : block 541 437 194 943 57 128 134 = 5152355 := by decide +kernel
private theorem row_57 : row 541 437 194 943 57 = 1450321300 := by
  rw [row_eq_block 541 437 194 943 57]
  have h0 : block 541 437 194 943 57 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 57 0 16 = 263163088 := advance (by decide) h0 b_57_0
  have h2 : block 541 437 194 943 57 0 32 = 508209269 := advance (by decide) h1 b_57_1
  have h3 : block 541 437 194 943 57 0 48 = 733911464 := advance (by decide) h2 b_57_2
  have h4 : block 541 437 194 943 57 0 64 = 938926392 := advance (by decide) h3 b_57_3
  have h5 : block 541 437 194 943 57 0 80 = 1121214601 := advance (by decide) h4 b_57_4
  have h6 : block 541 437 194 943 57 0 96 = 1273928186 := advance (by decide) h5 b_57_5
  have h7 : block 541 437 194 943 57 0 112 = 1386314802 := advance (by decide) h6 b_57_6
  have h8 : block 541 437 194 943 57 0 128 = 1445168945 := advance (by decide) h7 b_57_7
  have h9 : block 541 437 194 943 57 0 134 = 1450321300 := advance (by decide) h8 b_57_8
  exact h9
private theorem b_58_0 : block 541 437 194 943 58 0 16 = 262250130 := by decide +kernel
private theorem b_58_1 : block 541 437 194 943 58 16 32 = 243876199 := by decide +kernel
private theorem b_58_2 : block 541 437 194 943 58 32 48 = 224220575 := by decide +kernel
private theorem b_58_3 : block 541 437 194 943 58 48 64 = 203167058 := by decide +kernel
private theorem b_58_4 : block 541 437 194 943 58 64 80 = 179905589 := by decide +kernel
private theorem b_58_5 : block 541 437 194 943 58 80 96 = 149430785 := by decide +kernel
private theorem b_58_6 : block 541 437 194 943 58 96 112 = 107970248 := by decide +kernel
private theorem b_58_7 : block 541 437 194 943 58 112 128 = 53074831 := by decide +kernel
private theorem b_58_8 : block 541 437 194 943 58 128 132 = 2883939 := by decide +kernel
private theorem row_58 : row 541 437 194 943 58 = 1426779354 := by
  rw [row_eq_block 541 437 194 943 58]
  have h0 : block 541 437 194 943 58 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 58 0 16 = 262250130 := advance (by decide) h0 b_58_0
  have h2 : block 541 437 194 943 58 0 32 = 506126329 := advance (by decide) h1 b_58_1
  have h3 : block 541 437 194 943 58 0 48 = 730346904 := advance (by decide) h2 b_58_2
  have h4 : block 541 437 194 943 58 0 64 = 933513962 := advance (by decide) h3 b_58_3
  have h5 : block 541 437 194 943 58 0 80 = 1113419551 := advance (by decide) h4 b_58_4
  have h6 : block 541 437 194 943 58 0 96 = 1262850336 := advance (by decide) h5 b_58_5
  have h7 : block 541 437 194 943 58 0 112 = 1370820584 := advance (by decide) h6 b_58_6
  have h8 : block 541 437 194 943 58 0 128 = 1423895415 := advance (by decide) h7 b_58_7
  have h9 : block 541 437 194 943 58 0 132 = 1426779354 := advance (by decide) h8 b_58_8
  exact h9
private theorem b_59_0 : block 541 437 194 943 59 0 16 = 261320452 := by decide +kernel
private theorem b_59_1 : block 541 437 194 943 59 16 32 = 242679257 := by decide +kernel
private theorem b_59_2 : block 541 437 194 943 59 32 48 = 222701755 := by decide +kernel
private theorem b_59_3 : block 541 437 194 943 59 48 64 = 201271748 := by decide +kernel
private theorem b_59_4 : block 541 437 194 943 59 64 80 = 177445459 := by decide +kernel
private theorem b_59_5 : block 541 437 194 943 59 80 96 = 146045569 := by decide +kernel
private theorem b_59_6 : block 541 437 194 943 59 96 112 = 103428936 := by decide +kernel
private theorem b_59_7 : block 541 437 194 943 59 112 128 = 47148047 := by decide +kernel
private theorem b_59_8 : block 541 437 194 943 59 128 131 = 1307123 := by decide +kernel
private theorem row_59 : row 541 437 194 943 59 = 1403348346 := by
  rw [row_eq_block 541 437 194 943 59]
  have h0 : block 541 437 194 943 59 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 59 0 16 = 261320452 := advance (by decide) h0 b_59_0
  have h2 : block 541 437 194 943 59 0 32 = 503999709 := advance (by decide) h1 b_59_1
  have h3 : block 541 437 194 943 59 0 48 = 726701464 := advance (by decide) h2 b_59_2
  have h4 : block 541 437 194 943 59 0 64 = 927973212 := advance (by decide) h3 b_59_3
  have h5 : block 541 437 194 943 59 0 80 = 1105418671 := advance (by decide) h4 b_59_4
  have h6 : block 541 437 194 943 59 0 96 = 1251464240 := advance (by decide) h5 b_59_5
  have h7 : block 541 437 194 943 59 0 112 = 1354893176 := advance (by decide) h6 b_59_6
  have h8 : block 541 437 194 943 59 0 128 = 1402041223 := advance (by decide) h7 b_59_7
  have h9 : block 541 437 194 943 59 0 131 = 1403348346 := advance (by decide) h8 b_59_8
  exact h9
private theorem b_60_0 : block 541 437 194 943 60 0 16 = 260372710 := by decide +kernel
private theorem b_60_1 : block 541 437 194 943 60 16 32 = 241454011 := by decide +kernel
private theorem b_60_2 : block 541 437 194 943 60 32 48 = 221144391 := by decide +kernel
private theorem b_60_3 : block 541 437 194 943 60 48 64 = 199327654 := by decide +kernel
private theorem b_60_4 : block 541 437 194 943 60 64 80 = 174913951 := by decide +kernel
private theorem b_60_5 : block 541 437 194 943 60 80 96 = 142567697 := by decide +kernel
private theorem b_60_6 : block 541 437 194 943 60 96 112 = 98774488 := by decide +kernel
private theorem b_60_7 : block 541 437 194 943 60 112 128 = 41087647 := by decide +kernel
private theorem b_60_8 : block 541 437 194 943 60 128 129 = 292682 := by decide +kernel
private theorem row_60 : row 541 437 194 943 60 = 1379935231 := by
  rw [row_eq_block 541 437 194 943 60]
  have h0 : block 541 437 194 943 60 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 60 0 16 = 260372710 := advance (by decide) h0 b_60_0
  have h2 : block 541 437 194 943 60 0 32 = 501826721 := advance (by decide) h1 b_60_1
  have h3 : block 541 437 194 943 60 0 48 = 722971112 := advance (by decide) h2 b_60_2
  have h4 : block 541 437 194 943 60 0 64 = 922298766 := advance (by decide) h3 b_60_3
  have h5 : block 541 437 194 943 60 0 80 = 1097212717 := advance (by decide) h4 b_60_4
  have h6 : block 541 437 194 943 60 0 96 = 1239780414 := advance (by decide) h5 b_60_5
  have h7 : block 541 437 194 943 60 0 112 = 1338554902 := advance (by decide) h6 b_60_6
  have h8 : block 541 437 194 943 60 0 128 = 1379642549 := advance (by decide) h7 b_60_7
  have h9 : block 541 437 194 943 60 0 129 = 1379935231 := advance (by decide) h8 b_60_8
  exact h9
private theorem b_61_0 : block 541 437 194 943 61 0 16 = 259405560 := by decide +kernel
private theorem b_61_1 : block 541 437 194 943 61 16 32 = 240199117 := by decide +kernel
private theorem b_61_2 : block 541 437 194 943 61 32 48 = 219547139 := by decide +kernel
private theorem b_61_3 : block 541 437 194 943 61 48 64 = 197333432 := by decide +kernel
private theorem b_61_4 : block 541 437 194 943 61 64 80 = 172299167 := by decide +kernel
private theorem b_61_5 : block 541 437 194 943 61 80 96 = 138983185 := by decide +kernel
private theorem b_61_6 : block 541 437 194 943 61 96 112 = 93990872 := by decide +kernel
private theorem b_61_7 : block 541 437 194 943 61 112 128 = 34875551 := by decide +kernel
private theorem row_61 : row 541 437 194 943 61 = 1356634023 := by
  rw [row_eq_block 541 437 194 943 61]
  have h0 : block 541 437 194 943 61 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 61 0 16 = 259405560 := advance (by decide) h0 b_61_0
  have h2 : block 541 437 194 943 61 0 32 = 499604677 := advance (by decide) h1 b_61_1
  have h3 : block 541 437 194 943 61 0 48 = 719151816 := advance (by decide) h2 b_61_2
  have h4 : block 541 437 194 943 61 0 64 = 916485248 := advance (by decide) h3 b_61_3
  have h5 : block 541 437 194 943 61 0 80 = 1088784415 := advance (by decide) h4 b_61_4
  have h6 : block 541 437 194 943 61 0 96 = 1227767600 := advance (by decide) h5 b_61_5
  have h7 : block 541 437 194 943 61 0 112 = 1321758472 := advance (by decide) h6 b_61_6
  have h8 : block 541 437 194 943 61 0 128 = 1356634023 := advance (by decide) h7 b_61_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (57 + r)) 5 = 7017018254 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (57 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (57 + r)) 1 = 1450321300 := advanceRow h0 row_57
  have h2 : sumTo (fun r => row 541 437 194 943 (57 + r)) 2 = 2877100654 := advanceRow h1 row_58
  have h3 : sumTo (fun r => row 541 437 194 943 (57 + r)) 3 = 4280449000 := advanceRow h2 row_59
  have h4 : sumTo (fun r => row 541 437 194 943 (57 + r)) 4 = 5660384231 := advanceRow h3 row_60
  have h5 : sumTo (fun r => row 541 437 194 943 (57 + r)) 5 = 7017018254 := advanceRow h4 row_61
  exact h5

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank25
