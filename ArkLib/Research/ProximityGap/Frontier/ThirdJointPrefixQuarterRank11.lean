/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixBlocks

/-! # Kernel-checked joint-prefix rows 18..19 at rate 1/4

Splits each row into bounded second-jet blocks of width 16.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixQuarterRank11
open ThirdOrderAllWidthLists ThirdJointPrefixCount ThirdJointPrefixBlocks
set_option maxRecDepth 1000000

private theorem advanceRow {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a) (next : f i = b) :
    sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem b_18_0 : block 541 437 194 943 18 0 16 = 300053890 := by decide +kernel
private theorem b_18_1 : block 541 437 194 943 18 16 32 = 283973719 := by decide +kernel
private theorem b_18_2 : block 541 437 194 943 18 32 48 = 268796415 := by decide +kernel
private theorem b_18_3 : block 541 437 194 943 18 48 64 = 254405698 := by decide +kernel
private theorem b_18_4 : block 541 437 194 943 18 64 80 = 240712813 := by decide +kernel
private theorem b_18_5 : block 541 437 194 943 18 80 96 = 228393081 := by decide +kernel
private theorem b_18_6 : block 541 437 194 943 18 96 112 = 215917448 := by decide +kernel
private theorem b_18_7 : block 541 437 194 943 18 112 128 = 199278671 := by decide +kernel
private theorem b_18_8 : block 541 437 194 943 18 128 144 = 175933377 := by decide +kernel
private theorem b_18_9 : block 541 437 194 943 18 144 160 = 143433848 := by decide +kernel
private theorem b_18_10 : block 541 437 194 943 18 160 176 = 99315192 := by decide +kernel
private theorem b_18_11 : block 541 437 194 943 18 176 177 = 4433632 := by decide +kernel
private theorem row_18 : row 541 437 194 943 18 = 2414647784 := by
  rw [row_eq_block 541 437 194 943 18]
  have h0 : block 541 437 194 943 18 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 18 0 16 = 300053890 := advance (by decide) h0 b_18_0
  have h2 : block 541 437 194 943 18 0 32 = 584027609 := advance (by decide) h1 b_18_1
  have h3 : block 541 437 194 943 18 0 48 = 852824024 := advance (by decide) h2 b_18_2
  have h4 : block 541 437 194 943 18 0 64 = 1107229722 := advance (by decide) h3 b_18_3
  have h5 : block 541 437 194 943 18 0 80 = 1347942535 := advance (by decide) h4 b_18_4
  have h6 : block 541 437 194 943 18 0 96 = 1576335616 := advance (by decide) h5 b_18_5
  have h7 : block 541 437 194 943 18 0 112 = 1792253064 := advance (by decide) h6 b_18_6
  have h8 : block 541 437 194 943 18 0 128 = 1991531735 := advance (by decide) h7 b_18_7
  have h9 : block 541 437 194 943 18 0 144 = 2167465112 := advance (by decide) h8 b_18_8
  have h10 : block 541 437 194 943 18 0 160 = 2310898960 := advance (by decide) h9 b_18_9
  have h11 : block 541 437 194 943 18 0 176 = 2410214152 := advance (by decide) h10 b_18_10
  have h12 : block 541 437 194 943 18 0 177 = 2414647784 := advance (by decide) h11 b_18_11
  exact h12
private theorem b_19_0 : block 541 437 194 943 19 0 16 = 298744692 := by decide +kernel
private theorem b_19_1 : block 541 437 194 943 19 16 32 = 282806857 := by decide +kernel
private theorem b_19_2 : block 541 437 194 943 19 32 48 = 267717275 := by decide +kernel
private theorem b_19_3 : block 541 437 194 943 19 48 64 = 253359668 := by decide +kernel
private theorem b_19_4 : block 541 437 194 943 19 64 80 = 239645579 := by decide +kernel
private theorem b_19_5 : block 541 437 194 943 19 80 96 = 227240729 := by decide +kernel
private theorem b_19_6 : block 541 437 194 943 19 96 112 = 214451496 := by decide +kernel
private theorem b_19_7 : block 541 437 194 943 19 112 128 = 197256687 := by decide +kernel
private theorem b_19_8 : block 541 437 194 943 19 128 144 = 173125985 := by decide +kernel
private theorem b_19_9 : block 541 437 194 943 19 144 160 = 139611672 := by decide +kernel
private theorem b_19_10 : block 541 437 194 943 19 160 176 = 94248856 := by decide +kernel
private theorem row_19 : row 541 437 194 943 19 = 2388209496 := by
  rw [row_eq_block 541 437 194 943 19]
  have h0 : block 541 437 194 943 19 0 0 = 0 := by rfl
  have h1 : block 541 437 194 943 19 0 16 = 298744692 := advance (by decide) h0 b_19_0
  have h2 : block 541 437 194 943 19 0 32 = 581551549 := advance (by decide) h1 b_19_1
  have h3 : block 541 437 194 943 19 0 48 = 849268824 := advance (by decide) h2 b_19_2
  have h4 : block 541 437 194 943 19 0 64 = 1102628492 := advance (by decide) h3 b_19_3
  have h5 : block 541 437 194 943 19 0 80 = 1342274071 := advance (by decide) h4 b_19_4
  have h6 : block 541 437 194 943 19 0 96 = 1569514800 := advance (by decide) h5 b_19_5
  have h7 : block 541 437 194 943 19 0 112 = 1783966296 := advance (by decide) h6 b_19_6
  have h8 : block 541 437 194 943 19 0 128 = 1981222983 := advance (by decide) h7 b_19_7
  have h9 : block 541 437 194 943 19 0 144 = 2154348968 := advance (by decide) h8 b_19_8
  have h10 : block 541 437 194 943 19 0 160 = 2293960640 := advance (by decide) h9 b_19_9
  have h11 : block 541 437 194 943 19 0 176 = 2388209496 := advance (by decide) h10 b_19_10
  exact h11

set_option maxHeartbeats 5000000 in
theorem blockSum : sumTo (fun r => row 541 437 194 943 (18 + r)) 2 = 4802857280 := by
  have h0 : sumTo (fun r => row 541 437 194 943 (18 + r)) 0 = 0 := rfl
  have h1 : sumTo (fun r => row 541 437 194 943 (18 + r)) 1 = 2414647784 := advanceRow h0 row_18
  have h2 : sumTo (fun r => row 541 437 194 943 (18 + r)) 2 = 4802857280 := advanceRow h1 row_19
  exact h2

#print axioms blockSum
end ProximityGap.ThirdJointPrefixQuarterRank11
