/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 39..41 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank20
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_39_0 : block 541 437 194 943 39 0 16 = 278269372 := by decide +kernel
private theorem b_39_1 : block 541 437 194 943 39 16 32 = 263027857 := by decide +kernel
private theorem b_39_2 : block 541 437 194 943 39 32 48 = 247542315 := by decide +kernel
private theorem b_39_3 : block 541 437 194 943 39 48 64 = 231696508 := by decide +kernel
private theorem b_39_4 : block 541 437 194 943 39 64 80 = 215405809 := by decide +kernel
private theorem b_39_5 : block 541 437 194 943 39 80 96 = 197851649 := by decide +kernel
private theorem b_39_6 : block 541 437 194 943 39 96 112 = 174312136 := by decide +kernel
private theorem b_39_7 : block 541 437 194 943 39 112 128 = 141695887 := by decide +kernel
private theorem b_39_8 : block 541 437 194 943 39 128 144 = 97556225 := by decide +kernel
private theorem b_39_9 : block 541 437 194 943 39 144 156 = 35888358 := by decide +kernel
private theorem row_39 : row 541 437 194 943 39 = 1883246116 := by
  rw [row_eq_block 541 437 194 943 39]
  have h0 : block 541 437 194 943 39 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 39 0 16 = 278269372 := advance (by decide) h0 b_39_0
  have h2 : block 541 437 194 943 39 0 32 = 541297229 := advance (by decide) h1 b_39_1
  have h3 : block 541 437 194 943 39 0 48 = 788839544 := advance (by decide) h2 b_39_2
  have h4 : block 541 437 194 943 39 0 64 = 1020536052 := advance (by decide) h3 b_39_3
  have h5 : block 541 437 194 943 39 0 80 = 1235941861 := advance (by decide) h4 b_39_4
  have h6 : block 541 437 194 943 39 0 96 = 1433793510 := advance (by decide) h5 b_39_5
  have h7 : block 541 437 194 943 39 0 112 = 1608105646 := advance (by decide) h6 b_39_6
  have h8 : block 541 437 194 943 39 0 128 = 1749801533 := advance (by decide) h7 b_39_7
  have h9 : block 541 437 194 943 39 0 144 = 1847357758 := advance (by decide) h8 b_39_8
  have h10 : block 541 437 194 943 39 0 156 = 1883246116 := advance (by decide) h9 b_39_9
  exact h10
private theorem b_40_0 : block 541 437 194 943 40 0 16 = 277427550 := by decide +kernel
private theorem b_40_1 : block 541 437 194 943 40 16 32 = 262113331 := by decide +kernel
private theorem b_40_2 : block 541 437 194 943 40 32 48 = 246500471 := by decide +kernel
private theorem b_40_3 : block 541 437 194 943 40 48 64 = 230472734 := by decide +kernel
private theorem b_40_4 : block 541 437 194 943 40 64 80 = 213943571 := by decide +kernel
private theorem b_40_5 : block 541 437 194 943 40 80 96 = 195922417 := by decide +kernel
private theorem b_40_6 : block 541 437 194 943 40 96 112 = 171626168 := by decide +kernel
private theorem b_40_7 : block 541 437 194 943 40 112 128 = 138023807 := by decide +kernel
private theorem b_40_8 : block 541 437 194 943 40 128 144 = 92668657 := by decide +kernel
private theorem b_40_9 : block 541 437 194 943 40 144 155 = 30120530 := by decide +kernel
private theorem row_40 : row 541 437 194 943 40 = 1858819236 := by
  rw [row_eq_block 541 437 194 943 40]
  have h0 : block 541 437 194 943 40 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 40 0 16 = 277427550 := advance (by decide) h0 b_40_0
  have h2 : block 541 437 194 943 40 0 32 = 539540881 := advance (by decide) h1 b_40_1
  have h3 : block 541 437 194 943 40 0 48 = 786041352 := advance (by decide) h2 b_40_2
  have h4 : block 541 437 194 943 40 0 64 = 1016514086 := advance (by decide) h3 b_40_3
  have h5 : block 541 437 194 943 40 0 80 = 1230457657 := advance (by decide) h4 b_40_4
  have h6 : block 541 437 194 943 40 0 96 = 1426380074 := advance (by decide) h5 b_40_5
  have h7 : block 541 437 194 943 40 0 112 = 1598006242 := advance (by decide) h6 b_40_6
  have h8 : block 541 437 194 943 40 0 128 = 1736030049 := advance (by decide) h7 b_40_7
  have h9 : block 541 437 194 943 40 0 144 = 1828698706 := advance (by decide) h8 b_40_8
  have h10 : block 541 437 194 943 40 0 155 = 1858819236 := advance (by decide) h9 b_40_9
  exact h10
private theorem b_41_0 : block 541 437 194 943 41 0 16 = 276593200 := by decide +kernel
private theorem b_41_1 : block 541 437 194 943 41 16 32 = 261196037 := by decide +kernel
private theorem b_41_2 : block 541 437 194 943 41 32 48 = 245445619 := by decide +kernel
private theorem b_41_3 : block 541 437 194 943 41 48 64 = 229225712 := by decide +kernel
private theorem b_41_4 : block 541 437 194 943 41 64 80 = 212446645 := by decide +kernel
private theorem b_41_5 : block 541 437 194 943 41 80 96 = 193935857 := by decide +kernel
private theorem b_41_6 : block 541 437 194 943 41 96 112 = 168862392 := by decide +kernel
private theorem b_41_7 : block 541 437 194 943 41 112 128 = 134253439 := by decide +kernel
private theorem b_41_8 : block 541 437 194 943 41 128 144 = 87662321 := by decide +kernel
private theorem b_41_9 : block 541 437 194 943 41 144 154 = 24819960 := by decide +kernel
private theorem row_41 : row 541 437 194 943 41 = 1834441182 := by
  rw [row_eq_block 541 437 194 943 41]
  have h0 : block 541 437 194 943 41 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 41 0 16 = 276593200 := advance (by decide) h0 b_41_0
  have h2 : block 541 437 194 943 41 0 32 = 537789237 := advance (by decide) h1 b_41_1
  have h3 : block 541 437 194 943 41 0 48 = 783234856 := advance (by decide) h2 b_41_2
  have h4 : block 541 437 194 943 41 0 64 = 1012460568 := advance (by decide) h3 b_41_3
  have h5 : block 541 437 194 943 41 0 80 = 1224907213 := advance (by decide) h4 b_41_4
  have h6 : block 541 437 194 943 41 0 96 = 1418843070 := advance (by decide) h5 b_41_5
  have h7 : block 541 437 194 943 41 0 112 = 1587705462 := advance (by decide) h6 b_41_6
  have h8 : block 541 437 194 943 41 0 128 = 1721958901 := advance (by decide) h7 b_41_7
  have h9 : block 541 437 194 943 41 0 144 = 1809621222 := advance (by decide) h8 b_41_8
  have h10 : block 541 437 194 943 41 0 154 = 1834441182 := advance (by decide) h9 b_41_9
  exact h10

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (39 + r)) 3 = 5576506534 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (39 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (39 + r)) 1 = 1883246116 := advanceRow h0 row_39
  have h2 : sumTo (fun r => row 541 437 194 943 (39 + r)) 2 = 3742065352 := advanceRow h1 row_40
  have h3 : sumTo (fun r => row 541 437 194 943 (39 + r)) 3 = 5576506534 := advanceRow h2 row_41
  exact h3

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank20
