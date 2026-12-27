/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 33..35 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank18
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_33_0 : block 541 437 194 943 33 0 16 = 283552480 := by decide +kernel
private theorem b_33_1 : block 541 437 194 943 33 16 32 = 268532149 := by decide +kernel
private theorem b_33_2 : block 541 437 194 943 33 32 48 = 253595475 := by decide +kernel
private theorem b_33_3 : block 541 437 194 943 33 48 64 = 238626208 := by decide +kernel
private theorem b_33_4 : block 541 437 194 943 33 64 80 = 223540063 := by decide +kernel
private theorem b_33_5 : block 541 437 194 943 33 80 96 = 208323691 := by decide +kernel
private theorem b_33_6 : block 541 437 194 943 33 96 112 = 188894328 := by decide +kernel
private theorem b_33_7 : block 541 437 194 943 33 112 128 = 161764671 := by decide +kernel
private theorem b_33_8 : block 541 437 194 943 33 128 144 = 124487857 := by decide +kernel
private theorem b_33_9 : block 541 437 194 943 33 144 160 = 74616168 := by decide +kernel
private theorem b_33_10 : block 541 437 194 943 33 160 162 = 5097444 := by decide +kernel
private theorem row_33 : row 541 437 194 943 33 = 2031030534 := by
  rw [row_eq_block 541 437 194 943 33]
  have h0 : block 541 437 194 943 33 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 33 0 16 = 283552480 := advance (by decide) h0 b_33_0
  have h2 : block 541 437 194 943 33 0 32 = 552084629 := advance (by decide) h1 b_33_1
  have h3 : block 541 437 194 943 33 0 48 = 805680104 := advance (by decide) h2 b_33_2
  have h4 : block 541 437 194 943 33 0 64 = 1044306312 := advance (by decide) h3 b_33_3
  have h5 : block 541 437 194 943 33 0 80 = 1267846375 := advance (by decide) h4 b_33_4
  have h6 : block 541 437 194 943 33 0 96 = 1476170066 := advance (by decide) h5 b_33_5
  have h7 : block 541 437 194 943 33 0 112 = 1665064394 := advance (by decide) h6 b_33_6
  have h8 : block 541 437 194 943 33 0 128 = 1826829065 := advance (by decide) h7 b_33_7
  have h9 : block 541 437 194 943 33 0 144 = 1951316922 := advance (by decide) h8 b_33_8
  have h10 : block 541 437 194 943 33 0 160 = 2025933090 := advance (by decide) h9 b_33_9
  have h11 : block 541 437 194 943 33 0 162 = 2031030534 := advance (by decide) h10 b_33_10
  exact h11
private theorem b_34_0 : block 541 437 194 943 34 0 16 = 282637602 := by decide +kernel
private theorem b_34_1 : block 541 437 194 943 34 16 32 = 267606007 := by decide +kernel
private theorem b_34_2 : block 541 437 194 943 34 32 48 = 252603455 := by decide +kernel
private theorem b_34_3 : block 541 437 194 943 34 48 64 = 237513698 := by decide +kernel
private theorem b_34_4 : block 541 437 194 943 34 64 80 = 222252749 := by decide +kernel
private theorem b_34_5 : block 541 437 194 943 34 80 96 = 206700609 := by decide +kernel
private theorem b_34_6 : block 541 437 194 943 34 96 112 = 186637576 := by decide +kernel
private theorem b_34_7 : block 541 437 194 943 34 112 128 = 158644687 := by decide +kernel
private theorem b_34_8 : block 541 437 194 943 34 128 144 = 120275265 := by decide +kernel
private theorem b_34_9 : block 541 437 194 943 34 144 160 = 69081592 := by decide +kernel
private theorem b_34_10 : block 541 437 194 943 34 160 161 = 2282096 := by decide +kernel
private theorem row_34 : row 541 437 194 943 34 = 2006235336 := by
  rw [row_eq_block 541 437 194 943 34]
  have h0 : block 541 437 194 943 34 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 34 0 16 = 282637602 := advance (by decide) h0 b_34_0
  have h2 : block 541 437 194 943 34 0 32 = 550243609 := advance (by decide) h1 b_34_1
  have h3 : block 541 437 194 943 34 0 48 = 802847064 := advance (by decide) h2 b_34_2
  have h4 : block 541 437 194 943 34 0 64 = 1040360762 := advance (by decide) h3 b_34_3
  have h5 : block 541 437 194 943 34 0 80 = 1262613511 := advance (by decide) h4 b_34_4
  have h6 : block 541 437 194 943 34 0 96 = 1469314120 := advance (by decide) h5 b_34_5
  have h7 : block 541 437 194 943 34 0 112 = 1655951696 := advance (by decide) h6 b_34_6
  have h8 : block 541 437 194 943 34 0 128 = 1814596383 := advance (by decide) h7 b_34_7
  have h9 : block 541 437 194 943 34 0 144 = 1934871648 := advance (by decide) h8 b_34_8
  have h10 : block 541 437 194 943 34 0 160 = 2003953240 := advance (by decide) h9 b_34_9
  have h11 : block 541 437 194 943 34 0 161 = 2006235336 := advance (by decide) h10 b_34_10
  exact h11
private theorem b_35_0 : block 541 437 194 943 35 0 16 = 281738260 := by decide +kernel
private theorem b_35_1 : block 541 437 194 943 35 16 32 = 266685161 := by decide +kernel
private theorem b_35_2 : block 541 437 194 943 35 32 48 = 251606491 := by decide +kernel
private theorem b_35_3 : block 541 437 194 943 35 48 64 = 236386004 := by decide +kernel
private theorem b_35_4 : block 541 437 194 943 35 64 80 = 220940011 := by decide +kernel
private theorem b_35_5 : block 541 437 194 943 35 80 96 = 205031137 := by decide +kernel
private theorem b_35_6 : block 541 437 194 943 35 96 112 = 184313768 := by decide +kernel
private theorem b_35_7 : block 541 437 194 943 35 112 128 = 155437167 := by decide +kernel
private theorem b_35_8 : block 541 437 194 943 35 128 144 = 115954657 := by decide +kernel
private theorem b_35_9 : block 541 437 194 943 35 144 160 = 63418520 := by decide +kernel
private theorem row_35 : row 541 437 194 943 35 = 1981511176 := by
  rw [row_eq_block 541 437 194 943 35]
  have h0 : block 541 437 194 943 35 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 35 0 16 = 281738260 := advance (by decide) h0 b_35_0
  have h2 : block 541 437 194 943 35 0 32 = 548423421 := advance (by decide) h1 b_35_1
  have h3 : block 541 437 194 943 35 0 48 = 800029912 := advance (by decide) h2 b_35_2
  have h4 : block 541 437 194 943 35 0 64 = 1036415916 := advance (by decide) h3 b_35_3
  have h5 : block 541 437 194 943 35 0 80 = 1257355927 := advance (by decide) h4 b_35_4
  have h6 : block 541 437 194 943 35 0 96 = 1462387064 := advance (by decide) h5 b_35_5
  have h7 : block 541 437 194 943 35 0 112 = 1646700832 := advance (by decide) h6 b_35_6
  have h8 : block 541 437 194 943 35 0 128 = 1802137999 := advance (by decide) h7 b_35_7
  have h9 : block 541 437 194 943 35 0 144 = 1918092656 := advance (by decide) h8 b_35_8
  have h10 : block 541 437 194 943 35 0 160 = 1981511176 := advance (by decide) h9 b_35_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (33 + r)) 3 = 6018777046 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (33 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (33 + r)) 1 = 2031030534 := advanceRow h0 row_33
  have h2 : sumTo (fun r => row 541 437 194 943 (33 + r)) 2 = 4037265870 := advanceRow h1 row_34
  have h3 : sumTo (fun r => row 541 437 194 943 (33 + r)) 3 = 6018777046 := advanceRow h2 row_35
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank18
