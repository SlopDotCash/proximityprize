/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 11..13 at rate 1/2

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixHalfRank4
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_11_0 : block 598 353 152 775 11 0 16 = 362908941 := by decide +kernel
private theorem b_11_1 : block 598 353 152 775 11 16 32 = 343533346 := by decide +kernel
private theorem b_11_2 : block 598 353 152 775 11 32 48 = 323154921 := by decide +kernel
private theorem b_11_3 : block 598 353 152 775 11 48 64 = 301912205 := by decide +kernel
private theorem b_11_4 : block 598 353 152 775 11 64 80 = 281499022 := by decide +kernel
private theorem b_11_5 : block 598 353 152 775 11 80 96 = 258139681 := by decide +kernel
private theorem b_11_6 : block 598 353 152 775 11 96 112 = 226317759 := by decide +kernel
private theorem b_11_7 : block 598 353 152 775 11 112 128 = 183488232 := by decide +kernel
private theorem b_11_8 : block 598 353 152 775 11 128 142 = 114887748 := by decide +kernel
private theorem row_11 : row 598 353 152 775 11 = 2395841855 := by
  rw [row_eq_block 598 353 152 775 11]
  have h0 : block 598 353 152 775 11 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 11 0 16 = 362908941 := advance (by decide) h0 b_11_0
  have h2 : block 598 353 152 775 11 0 32 = 706442287 := advance (by decide) h1 b_11_1
  have h3 : block 598 353 152 775 11 0 48 = 1029597208 := advance (by decide) h2 b_11_2
  have h4 : block 598 353 152 775 11 0 64 = 1331509413 := advance (by decide) h3 b_11_3
  have h5 : block 598 353 152 775 11 0 80 = 1613008435 := advance (by decide) h4 b_11_4
  have h6 : block 598 353 152 775 11 0 96 = 1871148116 := advance (by decide) h5 b_11_5
  have h7 : block 598 353 152 775 11 0 112 = 2097465875 := advance (by decide) h6 b_11_6
  have h8 : block 598 353 152 775 11 0 128 = 2280954107 := advance (by decide) h7 b_11_7
  have h9 : block 598 353 152 775 11 0 142 = 2395841855 := advance (by decide) h8 b_11_8
  exact h9
private theorem b_12_0 : block 598 353 152 775 12 0 16 = 361994303 := by decide +kernel
private theorem b_12_1 : block 598 353 152 775 12 16 32 = 342411348 := by decide +kernel
private theorem b_12_2 : block 598 353 152 775 12 32 48 = 321772997 := by decide +kernel
private theorem b_12_3 : block 598 353 152 775 12 48 64 = 300219319 := by decide +kernel
private theorem b_12_4 : block 598 353 152 775 12 64 80 = 279409809 := by decide +kernel
private theorem b_12_5 : block 598 353 152 775 12 80 96 = 255329169 := by decide +kernel
private theorem b_12_6 : block 598 353 152 775 12 96 112 = 222539055 := by decide +kernel
private theorem b_12_7 : block 598 353 152 775 12 112 128 = 178514008 := by decide +kernel
private theorem b_12_8 : block 598 353 152 775 12 128 141 = 103248323 := by decide +kernel
private theorem row_12 : row 598 353 152 775 12 = 2365438331 := by
  rw [row_eq_block 598 353 152 775 12]
  have h0 : block 598 353 152 775 12 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 12 0 16 = 361994303 := advance (by decide) h0 b_12_0
  have h2 : block 598 353 152 775 12 0 32 = 704405651 := advance (by decide) h1 b_12_1
  have h3 : block 598 353 152 775 12 0 48 = 1026178648 := advance (by decide) h2 b_12_2
  have h4 : block 598 353 152 775 12 0 64 = 1326397967 := advance (by decide) h3 b_12_3
  have h5 : block 598 353 152 775 12 0 80 = 1605807776 := advance (by decide) h4 b_12_4
  have h6 : block 598 353 152 775 12 0 96 = 1861136945 := advance (by decide) h5 b_12_5
  have h7 : block 598 353 152 775 12 0 112 = 2083676000 := advance (by decide) h6 b_12_6
  have h8 : block 598 353 152 775 12 0 128 = 2262190008 := advance (by decide) h7 b_12_7
  have h9 : block 598 353 152 775 12 0 141 = 2365438331 := advance (by decide) h8 b_12_8
  exact h9
private theorem b_13_0 : block 598 353 152 775 13 0 16 = 361071105 := by decide +kernel
private theorem b_13_1 : block 598 353 152 775 13 16 32 = 341270806 := by decide +kernel
private theorem b_13_2 : block 598 353 152 775 13 32 48 = 320362545 := by decide +kernel
private theorem b_13_3 : block 598 353 152 775 13 48 64 = 298487921 := by decide +kernel
private theorem b_13_4 : block 598 353 152 775 13 64 80 = 277265659 := by decide +kernel
private theorem b_13_5 : block 598 353 152 775 13 80 96 = 252441169 := by decide +kernel
private theorem b_13_6 : block 598 353 152 775 13 96 112 = 218662639 := by decide +kernel
private theorem b_13_7 : block 598 353 152 775 13 112 128 = 173421848 := by decide +kernel
private theorem b_13_8 : block 598 353 152 775 13 128 140 = 92091757 := by decide +kernel
private theorem row_13 : row 598 353 152 775 13 = 2335075449 := by
  rw [row_eq_block 598 353 152 775 13]
  have h0 : block 598 353 152 775 13 0 0 = 0 := by rfl
  have h1 : block 598 353 152 775 13 0 16 = 361071105 := advance (by decide) h0 b_13_0
  have h2 : block 598 353 152 775 13 0 32 = 702341911 := advance (by decide) h1 b_13_1
  have h3 : block 598 353 152 775 13 0 48 = 1022704456 := advance (by decide) h2 b_13_2
  have h4 : block 598 353 152 775 13 0 64 = 1321192377 := advance (by decide) h3 b_13_3
  have h5 : block 598 353 152 775 13 0 80 = 1598458036 := advance (by decide) h4 b_13_4
  have h6 : block 598 353 152 775 13 0 96 = 1850899205 := advance (by decide) h5 b_13_5
  have h7 : block 598 353 152 775 13 0 112 = 2069561844 := advance (by decide) h6 b_13_6
  have h8 : block 598 353 152 775 13 0 128 = 2242983692 := advance (by decide) h7 b_13_7
  have h9 : block 598 353 152 775 13 0 140 = 2335075449 := advance (by decide) h8 b_13_8
  exact h9

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 598 353 152 775 (11 + r)) 3 = 7096355635 := by
  have h0 : sumTo (fun r => row 598 353 152 775 (11 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 598 353 152 775 (11 + r)) 1 = 2395841855 := advanceRow h0 row_11
  have h2 : sumTo (fun r => row 598 353 152 775 (11 + r)) 2 = 4761280186 := advanceRow h1 row_12
  have h3 : sumTo (fun r => row 598 353 152 775 (11 + r)) 3 = 7096355635 := advanceRow h2 row_13
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixHalfRank4
