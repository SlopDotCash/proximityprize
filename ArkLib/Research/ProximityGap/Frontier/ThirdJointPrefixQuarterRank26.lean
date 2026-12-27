/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 62..66 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank26
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_62_0 : block 541 437 194 943 62 0 16 = 258417658 := by decide +kernel
private theorem b_62_1 : block 541 437 194 943 62 16 32 = 238913231 := by decide +kernel
private theorem b_62_2 : block 541 437 194 943 62 32 48 = 217908655 := by decide +kernel
private theorem b_62_3 : block 541 437 194 943 62 48 64 = 195287738 := by decide +kernel
private theorem b_62_4 : block 541 437 194 943 62 64 80 = 169608367 := by decide +kernel
private theorem b_62_5 : block 541 437 194 943 62 80 96 = 135302177 := by decide +kernel
private theorem b_62_6 : block 541 437 194 943 62 96 112 = 89090280 := by decide +kernel
private theorem b_62_7 : block 541 437 194 943 62 112 126 = 28823025 := by decide +kernel
private theorem row_62 : row 541 437 194 943 62 = 1333351131 := by
  rw [row_eq_block 541 437 194 943 62]
  have h0 : block 541 437 194 943 62 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 62 0 16 = 258417658 := advance (by decide) h0 b_62_0
  have h2 : block 541 437 194 943 62 0 32 = 497330889 := advance (by decide) h1 b_62_1
  have h3 : block 541 437 194 943 62 0 48 = 715239544 := advance (by decide) h2 b_62_2
  have h4 : block 541 437 194 943 62 0 64 = 910527282 := advance (by decide) h3 b_62_3
  have h5 : block 541 437 194 943 62 0 80 = 1080135649 := advance (by decide) h4 b_62_4
  have h6 : block 541 437 194 943 62 0 96 = 1215437826 := advance (by decide) h5 b_62_5
  have h7 : block 541 437 194 943 62 0 112 = 1304528106 := advance (by decide) h6 b_62_6
  have h8 : block 541 437 194 943 62 0 126 = 1333351131 := advance (by decide) h7 b_62_7
  exact h8
private theorem b_63_0 : block 541 437 194 943 63 0 16 = 257407660 := by decide +kernel
private theorem b_63_1 : block 541 437 194 943 63 16 32 = 237595009 := by decide +kernel
private theorem b_63_2 : block 541 437 194 943 63 32 48 = 216227595 := by decide +kernel
private theorem b_63_3 : block 541 437 194 943 63 48 64 = 193188342 := by decide +kernel
private theorem b_63_4 : block 541 437 194 943 63 64 80 = 166829231 := by decide +kernel
private theorem b_63_5 : block 541 437 194 943 63 80 96 = 131510305 := by decide +kernel
private theorem b_63_6 : block 541 437 194 943 63 96 112 = 84056296 := by decide +kernel
private theorem b_63_7 : block 541 437 194 943 63 112 125 = 23367289 := by decide +kernel
private theorem row_63 : row 541 437 194 943 63 = 1310181727 := by
  rw [row_eq_block 541 437 194 943 63]
  have h0 : block 541 437 194 943 63 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 63 0 16 = 257407660 := advance (by decide) h0 b_63_0
  have h2 : block 541 437 194 943 63 0 32 = 495002669 := advance (by decide) h1 b_63_1
  have h3 : block 541 437 194 943 63 0 48 = 711230264 := advance (by decide) h2 b_63_2
  have h4 : block 541 437 194 943 63 0 64 = 904418606 := advance (by decide) h3 b_63_3
  have h5 : block 541 437 194 943 63 0 80 = 1071247837 := advance (by decide) h4 b_63_4
  have h6 : block 541 437 194 943 63 0 96 = 1202758142 := advance (by decide) h5 b_63_5
  have h7 : block 541 437 194 943 63 0 112 = 1286814438 := advance (by decide) h6 b_63_6
  have h8 : block 541 437 194 943 63 0 125 = 1310181727 := advance (by decide) h7 b_63_7
  exact h8
private theorem b_64_0 : block 541 437 194 943 64 0 16 = 256374222 := by decide +kernel
private theorem b_64_1 : block 541 437 194 943 64 16 32 = 236243107 := by decide +kernel
private theorem b_64_2 : block 541 437 194 943 64 32 48 = 214502615 := by decide +kernel
private theorem b_64_3 : block 541 437 194 943 64 48 64 = 191033862 := by decide +kernel
private theorem b_64_4 : block 541 437 194 943 64 64 80 = 163970239 := by decide +kernel
private theorem b_64_5 : block 541 437 194 943 64 80 96 = 127618097 := by decide +kernel
private theorem b_64_6 : block 541 437 194 943 64 96 112 = 78901496 := by decide +kernel
private theorem b_64_7 : block 541 437 194 943 64 112 123 = 18388018 := by decide +kernel
private theorem row_64 : row 541 437 194 943 64 = 1287031656 := by
  rw [row_eq_block 541 437 194 943 64]
  have h0 : block 541 437 194 943 64 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 64 0 16 = 256374222 := advance (by decide) h0 b_64_0
  have h2 : block 541 437 194 943 64 0 32 = 492617329 := advance (by decide) h1 b_64_1
  have h3 : block 541 437 194 943 64 0 48 = 707119944 := advance (by decide) h2 b_64_2
  have h4 : block 541 437 194 943 64 0 64 = 898153806 := advance (by decide) h3 b_64_3
  have h5 : block 541 437 194 943 64 0 80 = 1062124045 := advance (by decide) h4 b_64_4
  have h6 : block 541 437 194 943 64 0 96 = 1189742142 := advance (by decide) h5 b_64_5
  have h7 : block 541 437 194 943 64 0 112 = 1268643638 := advance (by decide) h6 b_64_6
  have h8 : block 541 437 194 943 64 0 123 = 1287031656 := advance (by decide) h7 b_64_7
  exact h8
private theorem b_65_0 : block 541 437 194 943 65 0 16 = 255316000 := by decide +kernel
private theorem b_65_1 : block 541 437 194 943 65 16 32 = 234856181 := by decide +kernel
private theorem b_65_2 : block 541 437 194 943 65 32 48 = 212732371 := by decide +kernel
private theorem b_65_3 : block 541 437 194 943 65 48 64 = 188821090 := by decide +kernel
private theorem b_65_4 : block 541 437 194 943 65 64 80 = 161018687 := by decide +kernel
private theorem b_65_5 : block 541 437 194 943 65 80 96 = 123610801 := by decide +kernel
private theorem b_65_6 : block 541 437 194 943 65 96 112 = 73609080 := by decide +kernel
private theorem b_65_7 : block 541 437 194 943 65 112 122 = 14033056 := by decide +kernel
private theorem row_65 : row 541 437 194 943 65 = 1263997266 := by
  rw [row_eq_block 541 437 194 943 65]
  have h0 : block 541 437 194 943 65 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 65 0 16 = 255316000 := advance (by decide) h0 b_65_0
  have h2 : block 541 437 194 943 65 0 32 = 490172181 := advance (by decide) h1 b_65_1
  have h3 : block 541 437 194 943 65 0 48 = 702904552 := advance (by decide) h2 b_65_2
  have h4 : block 541 437 194 943 65 0 64 = 891725642 := advance (by decide) h3 b_65_3
  have h5 : block 541 437 194 943 65 0 80 = 1052744329 := advance (by decide) h4 b_65_4
  have h6 : block 541 437 194 943 65 0 96 = 1176355130 := advance (by decide) h5 b_65_5
  have h7 : block 541 437 194 943 65 0 112 = 1249964210 := advance (by decide) h6 b_65_6
  have h8 : block 541 437 194 943 65 0 122 = 1263997266 := advance (by decide) h7 b_65_7
  exact h8
private theorem b_66_0 : block 541 437 194 943 66 0 16 = 254231650 := by decide +kernel
private theorem b_66_1 : block 541 437 194 943 66 16 32 = 233432887 := by decide +kernel
private theorem b_66_2 : block 541 437 194 943 66 32 48 = 210915519 := by decide +kernel
private theorem b_66_3 : block 541 437 194 943 66 48 64 = 186549496 := by decide +kernel
private theorem b_66_4 : block 541 437 194 943 66 64 80 = 157983439 := by decide +kernel
private theorem b_66_5 : block 541 437 194 943 66 80 96 = 119499329 := by decide +kernel
private theorem b_66_6 : block 541 437 194 943 66 96 112 = 68192008 := by decide +kernel
private theorem b_66_7 : block 541 437 194 943 66 112 120 = 10179492 := by decide +kernel
private theorem row_66 : row 541 437 194 943 66 = 1240983820 := by
  rw [row_eq_block 541 437 194 943 66]
  have h0 : block 541 437 194 943 66 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 66 0 16 = 254231650 := advance (by decide) h0 b_66_0
  have h2 : block 541 437 194 943 66 0 32 = 487664537 := advance (by decide) h1 b_66_1
  have h3 : block 541 437 194 943 66 0 48 = 698580056 := advance (by decide) h2 b_66_2
  have h4 : block 541 437 194 943 66 0 64 = 885129552 := advance (by decide) h3 b_66_3
  have h5 : block 541 437 194 943 66 0 80 = 1043112991 := advance (by decide) h4 b_66_4
  have h6 : block 541 437 194 943 66 0 96 = 1162612320 := advance (by decide) h5 b_66_5
  have h7 : block 541 437 194 943 66 0 112 = 1230804328 := advance (by decide) h6 b_66_6
  have h8 : block 541 437 194 943 66 0 120 = 1240983820 := advance (by decide) h7 b_66_7
  exact h8

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (62 + r)) 5 = 6435545600 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (62 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (62 + r)) 1 = 1333351131 := advanceRow h0 row_62
  have h2 : sumTo (fun r => row 541 437 194 943 (62 + r)) 2 = 2643532858 := advanceRow h1 row_63
  have h3 : sumTo (fun r => row 541 437 194 943 (62 + r)) 3 = 3930564514 := advanceRow h2 row_64
  have h4 : sumTo (fun r => row 541 437 194 943 (62 + r)) 4 = 5194561780 := advanceRow h3 row_65
  have h5 : sumTo (fun r => row 541 437 194 943 (62 + r)) 5 = 6435545600 := advanceRow h4 row_66
  exact h5

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank26
