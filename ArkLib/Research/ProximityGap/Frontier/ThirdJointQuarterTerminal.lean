/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRateQuarter

/-! # Exact terminal tail sum for ThirdJointRateQuarter (rate 1/4)

Evaluates each grade `t = 943..965` separately via kernel reduction and
assembles `ThirdJointRateQuarter.Counts.terminalRank`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointQuarterTerminal
open ThirdOrderAllWidthLists ThirdJointTerminalCount ThirdJointRateQuarter
set_option maxRecDepth 1000000

private def term (r : ℕ) : ℕ := terminal 541 (943 + r) (weight (943 + r)) 194

private theorem advance {i a b : ℕ} (prev : sumTo term i = a) (next : term i = b) :
    sumTo term (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem term_0 : term 0 = 10215 := by decide +kernel
private theorem term_1 : term 1 = 9165 := by decide +kernel
private theorem term_2 : term 2 = 8196 := by decide +kernel
private theorem term_3 : term 3 = 7308 := by decide +kernel
private theorem term_4 : term 4 = 5748 := by decide +kernel
private theorem term_5 : term 5 = 5068 := by decide +kernel
private theorem term_6 : term 6 = 4452 := by decide +kernel
private theorem term_7 : term 7 = 3892 := by decide +kernel
private theorem term_8 : term 8 = 2933 := by decide +kernel
private theorem term_9 : term 9 = 2527 := by decide +kernel
private theorem term_10 : term 10 = 2163 := by decide +kernel
private theorem term_11 : term 11 = 1841 := by decide +kernel
private theorem term_12 : term 12 = 1305 := by decide +kernel
private theorem term_13 : term 13 = 1085 := by decide +kernel
private theorem term_14 : term 14 = 895 := by decide +kernel
private theorem term_15 : term 15 = 730 := by decide +kernel
private theorem term_16 : term 16 = 590 := by decide +kernel
private theorem term_17 : term 17 = 370 := by decide +kernel
private theorem term_18 : term 18 = 286 := by decide +kernel
private theorem term_19 : term 19 = 218 := by decide +kernel
private theorem term_20 : term 20 = 162 := by decide +kernel
private theorem term_21 : term 21 = 83 := by decide +kernel
private theorem term_22 : term 22 = 57 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem terminalRank :
    tail 541 943 (965 + 1) weight (fun _ => 194) = 69289 := by
  change sumTo term 23 = _
  have h0 : sumTo term 0 = 0 := rfl
  have h1 : sumTo term 1 = 10215 := advance h0 term_0
  have h2 : sumTo term 2 = 19380 := advance h1 term_1
  have h3 : sumTo term 3 = 27576 := advance h2 term_2
  have h4 : sumTo term 4 = 34884 := advance h3 term_3
  have h5 : sumTo term 5 = 40632 := advance h4 term_4
  have h6 : sumTo term 6 = 45700 := advance h5 term_5
  have h7 : sumTo term 7 = 50152 := advance h6 term_6
  have h8 : sumTo term 8 = 54044 := advance h7 term_7
  have h9 : sumTo term 9 = 56977 := advance h8 term_8
  have h10 : sumTo term 10 = 59504 := advance h9 term_9
  have h11 : sumTo term 11 = 61667 := advance h10 term_10
  have h12 : sumTo term 12 = 63508 := advance h11 term_11
  have h13 : sumTo term 13 = 64813 := advance h12 term_12
  have h14 : sumTo term 14 = 65898 := advance h13 term_13
  have h15 : sumTo term 15 = 66793 := advance h14 term_14
  have h16 : sumTo term 16 = 67523 := advance h15 term_15
  have h17 : sumTo term 17 = 68113 := advance h16 term_16
  have h18 : sumTo term 18 = 68483 := advance h17 term_17
  have h19 : sumTo term 19 = 68769 := advance h18 term_18
  have h20 : sumTo term 20 = 68987 := advance h19 term_19
  have h21 : sumTo term 21 = 69149 := advance h20 term_20
  have h22 : sumTo term 22 = 69232 := advance h21 term_21
  have h23 : sumTo term 23 = 69289 := advance h22 term_22
  exact h23

#print axioms terminalRank
end ProximityGap.ThirdJointQuarterTerminal
