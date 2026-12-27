/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 16..17 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank10
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_16_0 : block 541 437 194 943 16 0 16 = 302784740 := by decide +kernel
private theorem b_16_1 : block 541 437 194 943 16 16 32 = 286389187 := by decide +kernel
private theorem b_16_2 : block 541 437 194 943 16 32 48 = 271005719 := by decide +kernel
private theorem b_16_3 : block 541 437 194 943 16 48 64 = 256518062 := by decide +kernel
private theorem b_16_4 : block 541 437 194 943 16 64 80 = 242836865 := by decide +kernel
private theorem b_16_5 : block 541 437 194 943 16 80 96 = 230647887 := by decide +kernel
private theorem b_16_6 : block 541 437 194 943 16 96 112 = 218735992 := by decide +kernel
private theorem b_16_7 : block 541 437 194 943 16 112 128 = 203147839 := by decide +kernel
private theorem b_16_8 : block 541 437 194 943 16 128 144 = 181311921 := by decide +kernel
private theorem b_16_9 : block 541 437 194 943 16 144 160 = 150780520 := by decide +kernel
private theorem b_16_10 : block 541 437 194 943 16 160 176 = 109088744 := by decide +kernel
private theorem b_16_11 : block 541 437 194 943 16 176 179 = 14745846 := by decide +kernel
private theorem row_16 : row 541 437 194 943 16 = 2467993322 := by
  rw [row_eq_block 541 437 194 943 16]
  have h0 : block 541 437 194 943 16 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 16 0 16 = 302784740 := advance (by decide) h0 b_16_0
  have h2 : block 541 437 194 943 16 0 32 = 589173927 := advance (by decide) h1 b_16_1
  have h3 : block 541 437 194 943 16 0 48 = 860179646 := advance (by decide) h2 b_16_2
  have h4 : block 541 437 194 943 16 0 64 = 1116697708 := advance (by decide) h3 b_16_3
  have h5 : block 541 437 194 943 16 0 80 = 1359534573 := advance (by decide) h4 b_16_4
  have h6 : block 541 437 194 943 16 0 96 = 1590182460 := advance (by decide) h5 b_16_5
  have h7 : block 541 437 194 943 16 0 112 = 1808918452 := advance (by decide) h6 b_16_6
  have h8 : block 541 437 194 943 16 0 128 = 2012066291 := advance (by decide) h7 b_16_7
  have h9 : block 541 437 194 943 16 0 144 = 2193378212 := advance (by decide) h8 b_16_8
  have h10 : block 541 437 194 943 16 0 160 = 2344158732 := advance (by decide) h9 b_16_9
  have h11 : block 541 437 194 943 16 0 176 = 2453247476 := advance (by decide) h10 b_16_10
  have h12 : block 541 437 194 943 16 0 179 = 2467993322 := advance (by decide) h11 b_16_11
  exact h12
private theorem b_17_0 : block 541 437 194 943 17 0 16 = 301400127 := by decide +kernel
private theorem b_17_1 : block 541 437 194 943 17 16 32 = 285167381 := by decide +kernel
private theorem b_17_2 : block 541 437 194 943 17 32 48 = 269892115 := by decide +kernel
private theorem b_17_3 : block 541 437 194 943 17 48 64 = 255458048 := by decide +kernel
private theorem b_17_4 : block 541 437 194 943 17 64 80 = 241776127 := by decide +kernel
private theorem b_17_5 : block 541 437 194 943 17 80 96 = 229528243 := by decide +kernel
private theorem b_17_6 : block 541 437 194 943 17 96 112 = 217345016 := by decide +kernel
private theorem b_17_7 : block 541 437 194 943 17 112 128 = 201241791 := by decide +kernel
private theorem b_17_8 : block 541 437 194 943 17 128 144 = 178661425 := by decide +kernel
private theorem b_17_9 : block 541 437 194 943 17 144 160 = 147156200 := by decide +kernel
private theorem b_17_10 : block 541 437 194 943 17 160 176 = 104261224 := by decide +kernel
private theorem b_17_11 : block 541 437 194 943 17 176 178 = 9352580 := by decide +kernel
private theorem row_17 : row 541 437 194 943 17 = 2441240277 := by
  rw [row_eq_block 541 437 194 943 17]
  have h0 : block 541 437 194 943 17 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 17 0 16 = 301400127 := advance (by decide) h0 b_17_0
  have h2 : block 541 437 194 943 17 0 32 = 586567508 := advance (by decide) h1 b_17_1
  have h3 : block 541 437 194 943 17 0 48 = 856459623 := advance (by decide) h2 b_17_2
  have h4 : block 541 437 194 943 17 0 64 = 1111917671 := advance (by decide) h3 b_17_3
  have h5 : block 541 437 194 943 17 0 80 = 1353693798 := advance (by decide) h4 b_17_4
  have h6 : block 541 437 194 943 17 0 96 = 1583222041 := advance (by decide) h5 b_17_5
  have h7 : block 541 437 194 943 17 0 112 = 1800567057 := advance (by decide) h6 b_17_6
  have h8 : block 541 437 194 943 17 0 128 = 2001808848 := advance (by decide) h7 b_17_7
  have h9 : block 541 437 194 943 17 0 144 = 2180470273 := advance (by decide) h8 b_17_8
  have h10 : block 541 437 194 943 17 0 160 = 2327626473 := advance (by decide) h9 b_17_9
  have h11 : block 541 437 194 943 17 0 176 = 2431887697 := advance (by decide) h10 b_17_10
  have h12 : block 541 437 194 943 17 0 178 = 2441240277 := advance (by decide) h11 b_17_11
  exact h12

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (16 + r)) 2 = 4909233599 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (16 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (16 + r)) 1 = 2467993322 := advanceRow h0 row_16
  have h2 : sumTo (fun r => row 541 437 194 943 (16 + r)) 2 = 4909233599 := advanceRow h1 row_17
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank10
