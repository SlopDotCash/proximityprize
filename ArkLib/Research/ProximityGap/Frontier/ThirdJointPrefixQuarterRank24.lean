/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 53..56 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank24
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_53_0 : block 541 437 194 943 53 0 16 = 266674600 := by decide +kernel
private theorem b_53_1 : block 541 437 194 943 53 16 32 = 249483389 := by decide +kernel
private theorem b_53_2 : block 541 437 194 943 53 32 48 = 231283555 := by decide +kernel
private theorem b_53_3 : block 541 437 194 943 53 48 64 = 211958888 := by decide +kernel
private theorem b_53_4 : block 541 437 194 943 53 64 80 = 191143975 := by decide +kernel
private theorem b_53_5 : block 541 437 194 943 53 80 96 = 164931025 := by decide +kernel
private theorem b_53_6 : block 541 437 194 943 53 96 112 = 128925336 := by decide +kernel
private theorem b_53_7 : block 541 437 194 943 53 112 128 = 80631647 := by decide +kernel
private theorem b_53_8 : block 541 437 194 943 53 128 140 = 20009162 := by decide +kernel
private theorem row_53 : row 541 437 194 943 53 = 1545041577 := by
  rw [row_eq_block 541 437 194 943 53]
  have h0 : block 541 437 194 943 53 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 53 0 16 = 266674600 := advance (by decide) h0 b_53_0
  have h2 : block 541 437 194 943 53 0 32 = 516157989 := advance (by decide) h1 b_53_1
  have h3 : block 541 437 194 943 53 0 48 = 747441544 := advance (by decide) h2 b_53_2
  have h4 : block 541 437 194 943 53 0 64 = 959400432 := advance (by decide) h3 b_53_3
  have h5 : block 541 437 194 943 53 0 80 = 1150544407 := advance (by decide) h4 b_53_4
  have h6 : block 541 437 194 943 53 0 96 = 1315475432 := advance (by decide) h5 b_53_5
  have h7 : block 541 437 194 943 53 0 112 = 1444400768 := advance (by decide) h6 b_53_6
  have h8 : block 541 437 194 943 53 0 128 = 1525032415 := advance (by decide) h7 b_53_7
  have h9 : block 541 437 194 943 53 0 140 = 1545041577 := advance (by decide) h8 b_53_8
  exact h9
private theorem b_54_0 : block 541 437 194 943 54 0 16 = 265815082 := by decide +kernel
private theorem b_54_1 : block 541 437 194 943 54 16 32 = 248407807 := by decide +kernel
private theorem b_54_2 : block 541 437 194 943 54 32 48 = 229937295 := by decide +kernel
private theorem b_54_3 : block 541 437 194 943 54 48 64 = 210287338 := by decide +kernel
private theorem b_54_4 : block 541 437 194 943 54 64 80 = 189029143 := by decide +kernel
private theorem b_54_5 : block 541 437 194 943 54 80 96 = 162014177 := by decide +kernel
private theorem b_54_6 : block 541 437 194 943 54 96 112 = 124960936 := by decide +kernel
private theorem b_54_7 : block 541 437 194 943 54 112 128 = 75390319 := by decide +kernel
private theorem b_54_8 : block 541 437 194 943 54 128 138 = 15399224 := by decide +kernel
private theorem row_54 : row 541 437 194 943 54 = 1521241321 := by
  rw [row_eq_block 541 437 194 943 54]
  have h0 : block 541 437 194 943 54 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 54 0 16 = 265815082 := advance (by decide) h0 b_54_0
  have h2 : block 541 437 194 943 54 0 32 = 514222889 := advance (by decide) h1 b_54_1
  have h3 : block 541 437 194 943 54 0 48 = 744160184 := advance (by decide) h2 b_54_2
  have h4 : block 541 437 194 943 54 0 64 = 954447522 := advance (by decide) h3 b_54_3
  have h5 : block 541 437 194 943 54 0 80 = 1143476665 := advance (by decide) h4 b_54_4
  have h6 : block 541 437 194 943 54 0 96 = 1305490842 := advance (by decide) h5 b_54_5
  have h7 : block 541 437 194 943 54 0 112 = 1430451778 := advance (by decide) h6 b_54_6
  have h8 : block 541 437 194 943 54 0 128 = 1505842097 := advance (by decide) h7 b_54_7
  have h9 : block 541 437 194 943 54 0 138 = 1521241321 := advance (by decide) h8 b_54_8
  exact h9
private theorem b_55_0 : block 541 437 194 943 55 0 16 = 264944220 := by decide +kernel
private theorem b_55_1 : block 541 437 194 943 55 16 32 = 247310641 := by decide +kernel
private theorem b_55_2 : block 541 437 194 943 55 32 48 = 228559211 := by decide +kernel
private theorem b_55_3 : block 541 437 194 943 55 48 64 = 208573724 := by decide +kernel
private theorem b_55_4 : block 541 437 194 943 55 64 80 = 186847793 := by decide +kernel
private theorem b_55_5 : block 541 437 194 943 55 80 96 = 159003361 := by decide +kernel
private theorem b_55_6 : block 541 437 194 943 55 96 112 = 120880040 := by decide +kernel
private theorem b_55_7 : block 541 437 194 943 55 112 128 = 70009967 := by decide +kernel
private theorem b_55_8 : block 541 437 194 943 55 128 137 = 11422944 := by decide +kernel
private theorem row_55 : row 541 437 194 943 55 = 1497551901 := by
  rw [row_eq_block 541 437 194 943 55]
  have h0 : block 541 437 194 943 55 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 55 0 16 = 264944220 := advance (by decide) h0 b_55_0
  have h2 : block 541 437 194 943 55 0 32 = 512254861 := advance (by decide) h1 b_55_1
  have h3 : block 541 437 194 943 55 0 48 = 740814072 := advance (by decide) h2 b_55_2
  have h4 : block 541 437 194 943 55 0 64 = 949387796 := advance (by decide) h3 b_55_3
  have h5 : block 541 437 194 943 55 0 80 = 1136235589 := advance (by decide) h4 b_55_4
  have h6 : block 541 437 194 943 55 0 96 = 1295238950 := advance (by decide) h5 b_55_5
  have h7 : block 541 437 194 943 55 0 112 = 1416118990 := advance (by decide) h6 b_55_6
  have h8 : block 541 437 194 943 55 0 128 = 1486128957 := advance (by decide) h7 b_55_7
  have h9 : block 541 437 194 943 55 0 137 = 1497551901 := advance (by decide) h8 b_55_8
  exact h9
private theorem b_56_0 : block 541 437 194 943 56 0 16 = 264060670 := by decide +kernel
private theorem b_56_1 : block 541 437 194 943 56 16 32 = 246190547 := by decide +kernel
private theorem b_56_2 : block 541 437 194 943 56 32 48 = 227147959 := by decide +kernel
private theorem b_56_3 : block 541 437 194 943 56 48 64 = 206816702 := by decide +kernel
private theorem b_56_4 : block 541 437 194 943 56 64 80 = 184603963 := by decide +kernel
private theorem b_56_5 : block 541 437 194 943 56 80 96 = 155907569 := by decide +kernel
private theorem b_56_6 : block 541 437 194 943 56 96 112 = 116693688 := by decide +kernel
private theorem b_56_7 : block 541 437 194 943 56 112 128 = 64503679 := by decide +kernel
private theorem b_56_8 : block 541 437 194 943 56 128 135 = 7956533 := by decide +kernel
private theorem row_56 : row 541 437 194 943 56 = 1473881310 := by
  rw [row_eq_block 541 437 194 943 56]
  have h0 : block 541 437 194 943 56 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 56 0 16 = 264060670 := advance (by decide) h0 b_56_0
  have h2 : block 541 437 194 943 56 0 32 = 510251217 := advance (by decide) h1 b_56_1
  have h3 : block 541 437 194 943 56 0 48 = 737399176 := advance (by decide) h2 b_56_2
  have h4 : block 541 437 194 943 56 0 64 = 944215878 := advance (by decide) h3 b_56_3
  have h5 : block 541 437 194 943 56 0 80 = 1128819841 := advance (by decide) h4 b_56_4
  have h6 : block 541 437 194 943 56 0 96 = 1284727410 := advance (by decide) h5 b_56_5
  have h7 : block 541 437 194 943 56 0 112 = 1401421098 := advance (by decide) h6 b_56_6
  have h8 : block 541 437 194 943 56 0 128 = 1465924777 := advance (by decide) h7 b_56_7
  have h9 : block 541 437 194 943 56 0 135 = 1473881310 := advance (by decide) h8 b_56_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (53 + r)) 4 = 6037716109 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (53 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (53 + r)) 1 = 1545041577 := advanceRow h0 row_53
  have h2 : sumTo (fun r => row 541 437 194 943 (53 + r)) 2 = 3066282898 := advanceRow h1 row_54
  have h3 : sumTo (fun r => row 541 437 194 943 (53 + r)) 3 = 4563834799 := advanceRow h2 row_55
  have h4 : sumTo (fun r => row 541 437 194 943 (53 + r)) 4 = 6037716109 := advanceRow h3 row_56
  exact h4

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank24
