/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 63..65 at rate 1/8

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixEighthRank43
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_63_0 : block 530 525 231 1220 63 0 16 = 267986231 := by decide +kernel
private theorem b_63_1 : block 530 525 231 1220 63 16 32 = 253568826 := by decide +kernel
private theorem b_63_2 : block 530 525 231 1220 63 32 48 = 239318799 := by decide +kernel
private theorem b_63_3 : block 530 525 231 1220 63 48 64 = 225119671 := by decide +kernel
private theorem b_63_4 : block 530 525 231 1220 63 64 80 = 210855162 := by decide +kernel
private theorem b_63_5 : block 530 525 231 1220 63 80 96 = 196120359 := by decide +kernel
private theorem b_63_6 : block 530 525 231 1220 63 96 112 = 177518055 := by decide +kernel
private theorem b_63_7 : block 530 525 231 1220 63 112 128 = 151437913 := by decide +kernel
private theorem b_63_8 : block 530 525 231 1220 63 128 144 = 115418144 := by decide +kernel
private theorem b_63_9 : block 530 525 231 1220 63 144 160 = 67012071 := by decide +kernel
private theorem b_63_10 : block 530 525 231 1220 63 160 169 = 10954740 := by decide +kernel
private theorem row_63 : row 530 525 231 1220 63 = 1915309971 := by
  rw [row_eq_block 530 525 231 1220 63]
  have h0 : block 530 525 231 1220 63 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 63 0 16 = 267986231 := advance (by decide) h0 b_63_0
  have h2 : block 530 525 231 1220 63 0 32 = 521555057 := advance (by decide) h1 b_63_1
  have h3 : block 530 525 231 1220 63 0 48 = 760873856 := advance (by decide) h2 b_63_2
  have h4 : block 530 525 231 1220 63 0 64 = 985993527 := advance (by decide) h3 b_63_3
  have h5 : block 530 525 231 1220 63 0 80 = 1196848689 := advance (by decide) h4 b_63_4
  have h6 : block 530 525 231 1220 63 0 96 = 1392969048 := advance (by decide) h5 b_63_5
  have h7 : block 530 525 231 1220 63 0 112 = 1570487103 := advance (by decide) h6 b_63_6
  have h8 : block 530 525 231 1220 63 0 128 = 1721925016 := advance (by decide) h7 b_63_7
  have h9 : block 530 525 231 1220 63 0 144 = 1837343160 := advance (by decide) h8 b_63_8
  have h10 : block 530 525 231 1220 63 0 160 = 1904355231 := advance (by decide) h9 b_63_9
  have h11 : block 530 525 231 1220 63 0 169 = 1915309971 := advance (by decide) h10 b_63_10
  exact h11
private theorem b_64_0 : block 530 525 231 1220 64 0 16 = 267080803 := by decide +kernel
private theorem b_64_1 : block 530 525 231 1220 64 16 32 = 252667836 := by decide +kernel
private theorem b_64_2 : block 530 525 231 1220 64 32 48 = 238367633 := by decide +kernel
private theorem b_64_3 : block 530 525 231 1220 64 48 64 = 224063715 := by decide +kernel
private theorem b_64_4 : block 530 525 231 1220 64 64 80 = 209639804 := by decide +kernel
private theorem b_64_5 : block 530 525 231 1220 64 80 96 = 194625261 := by decide +kernel
private theorem b_64_6 : block 530 525 231 1220 64 96 112 = 175431463 := by decide +kernel
private theorem b_64_7 : block 530 525 231 1220 64 112 128 = 148523929 := by decide +kernel
private theorem b_64_8 : block 530 525 231 1220 64 128 144 = 111447392 := by decide +kernel
private theorem b_64_9 : block 530 525 231 1220 64 144 160 = 61755175 := by decide +kernel
private theorem b_64_10 : block 530 525 231 1220 64 160 167 = 7631593 := by decide +kernel
private theorem row_64 : row 530 525 231 1220 64 = 1891234604 := by
  rw [row_eq_block 530 525 231 1220 64]
  have h0 : block 530 525 231 1220 64 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 64 0 16 = 267080803 := advance (by decide) h0 b_64_0
  have h2 : block 530 525 231 1220 64 0 32 = 519748639 := advance (by decide) h1 b_64_1
  have h3 : block 530 525 231 1220 64 0 48 = 758116272 := advance (by decide) h2 b_64_2
  have h4 : block 530 525 231 1220 64 0 64 = 982179987 := advance (by decide) h3 b_64_3
  have h5 : block 530 525 231 1220 64 0 80 = 1191819791 := advance (by decide) h4 b_64_4
  have h6 : block 530 525 231 1220 64 0 96 = 1386445052 := advance (by decide) h5 b_64_5
  have h7 : block 530 525 231 1220 64 0 112 = 1561876515 := advance (by decide) h6 b_64_6
  have h8 : block 530 525 231 1220 64 0 128 = 1710400444 := advance (by decide) h7 b_64_7
  have h9 : block 530 525 231 1220 64 0 144 = 1821847836 := advance (by decide) h8 b_64_8
  have h10 : block 530 525 231 1220 64 0 160 = 1883603011 := advance (by decide) h9 b_64_9
  have h11 : block 530 525 231 1220 64 0 167 = 1891234604 := advance (by decide) h10 b_64_10
  exact h11
private theorem b_65_0 : block 530 525 231 1220 65 0 16 = 266192655 := by decide +kernel
private theorem b_65_1 : block 530 525 231 1220 65 16 32 = 251773886 := by decide +kernel
private theorem b_65_2 : block 530 525 231 1220 65 32 48 = 237413267 := by decide +kernel
private theorem b_65_3 : block 530 525 231 1220 65 48 64 = 222994319 := by decide +kernel
private theorem b_65_4 : block 530 525 231 1220 65 64 80 = 208400766 := by decide +kernel
private theorem b_65_5 : block 530 525 231 1220 65 80 96 = 193082986 := by decide +kernel
private theorem b_65_6 : block 530 525 231 1220 65 96 112 = 173272551 := by decide +kernel
private theorem b_65_7 : block 530 525 231 1220 65 112 128 = 145515097 := by decide +kernel
private theorem b_65_8 : block 530 525 231 1220 65 128 144 = 107359264 := by decide +kernel
private theorem b_65_9 : block 530 525 231 1220 65 144 160 = 56358375 := by decide +kernel
private theorem b_65_10 : block 530 525 231 1220 65 160 166 = 4942684 := by decide +kernel
private theorem row_65 : row 530 525 231 1220 65 = 1867305850 := by
  rw [row_eq_block 530 525 231 1220 65]
  have h0 : block 530 525 231 1220 65 0 0 = 0 := by rfl
  have h1 : block 530 525 231 1220 65 0 16 = 266192655 := advance (by decide) h0 b_65_0
  have h2 : block 530 525 231 1220 65 0 32 = 517966541 := advance (by decide) h1 b_65_1
  have h3 : block 530 525 231 1220 65 0 48 = 755379808 := advance (by decide) h2 b_65_2
  have h4 : block 530 525 231 1220 65 0 64 = 978374127 := advance (by decide) h3 b_65_3
  have h5 : block 530 525 231 1220 65 0 80 = 1186774893 := advance (by decide) h4 b_65_4
  have h6 : block 530 525 231 1220 65 0 96 = 1379857879 := advance (by decide) h5 b_65_5
  have h7 : block 530 525 231 1220 65 0 112 = 1553130430 := advance (by decide) h6 b_65_6
  have h8 : block 530 525 231 1220 65 0 128 = 1698645527 := advance (by decide) h7 b_65_7
  have h9 : block 530 525 231 1220 65 0 144 = 1806004791 := advance (by decide) h8 b_65_8
  have h10 : block 530 525 231 1220 65 0 160 = 1862363166 := advance (by decide) h9 b_65_9
  have h11 : block 530 525 231 1220 65 0 166 = 1867305850 := advance (by decide) h10 b_65_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 530 525 231 1220 (63 + r)) 3 = 5673850425 := by
  have h0 : sumTo (fun r => row 530 525 231 1220 (63 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 530 525 231 1220 (63 + r)) 1 = 1915309971 := advanceRow h0 row_63
  have h2 : sumTo (fun r => row 530 525 231 1220 (63 + r)) 2 = 3806544575 := advanceRow h1 row_64
  have h3 : sumTo (fun r => row 530 525 231 1220 (63 + r)) 3 = 5673850425 := advanceRow h2 row_65
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixEighthRank43
