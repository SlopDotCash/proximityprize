/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointRateHalf

/-! # Exact terminal tail sum for ThirdJointRateHalf (rate 1/2)

Evaluates each grade `t = 775..808` separately via kernel reduction and
assembles `ThirdJointRateHalf.Counts.terminalRank`.
-/
set_option autoImplicit false
namespace ProximityGap.ThirdJointHalfTerminal
open ThirdOrderAllWidthLists ThirdJointTerminalCount ThirdJointRateHalf
set_option maxRecDepth 1000000

private def term (r : ℕ) : ℕ := terminal 598 (775 + r) (weight (775 + r)) 152

private theorem advance {i a b : ℕ} (prev : sumTo term i = a) (next : term i = b) :
    sumTo term (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem term_0 : term 0 = 5282932 := by decide +kernel
private theorem term_1 : term 1 = 5165858 := by decide +kernel
private theorem term_2 : term 2 = 5050716 := by decide +kernel
private theorem term_3 : term 3 = 4937466 := by decide +kernel
private theorem term_4 : term 4 = 4716613 := by decide +kernel
private theorem term_5 : term 5 = 4608973 := by decide +kernel
private theorem term_6 : term 6 = 4503152 := by decide +kernel
private theorem term_7 : term 7 = 4399153 := by decide +kernel
private theorem term_8 : term 8 = 4296936 := by decide +kernel
private theorem term_9 : term 9 = 4097817 := by decide +kernel
private theorem term_10 : term 10 = 4000878 := by decide +kernel
private theorem term_11 : term 11 = 3905647 := by decide +kernel
private theorem term_12 : term 12 = 3812126 := by decide +kernel
private theorem term_13 : term 13 = 3630099 := by decide +kernel
private theorem term_14 : term 14 = 3541555 := by decide +kernel
private theorem term_15 : term 15 = 3454646 := by decide +kernel
private theorem term_16 : term 16 = 3369333 := by decide +kernel
private theorem term_17 : term 17 = 3203459 := by decide +kernel
private theorem term_18 : term 18 = 2890147 := by decide +kernel
private theorem term_19 : term 19 = 2600397 := by decide +kernel
private theorem term_20 : term 20 = 2332998 := by decide +kernel
private theorem term_21 : term 21 = 2086770 := by decide +kernel
private theorem term_22 : term 22 = 1807015 := by decide +kernel
private theorem term_23 : term 23 = 1556368 := by decide +kernel
private theorem term_24 : term 24 = 1332752 := by decide +kernel
private theorem term_25 : term 25 = 1134135 := by decide +kernel
private theorem term_26 : term 26 = 926086 := by decide +kernel
private theorem term_27 : term 27 = 721098 := by decide +kernel
private theorem term_28 : term 28 = 552175 := by decide +kernel
private theorem term_29 : term 29 = 397532 := by decide +kernel
private theorem term_30 : term 30 = 265111 := by decide +kernel
private theorem term_31 : term 31 = 160113 := by decide +kernel
private theorem term_32 : term 32 = 74280 := by decide +kernel
private theorem term_33 : term 33 = 16885 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem terminalRank :
    tail 598 775 (808 + 1) weight (fun _ => 152) = 94831221 := by
  change sumTo term 34 = _
  have h0 : sumTo term 0 = 0 := rfl
  have h1 : sumTo term 1 = 5282932 := advance h0 term_0
  have h2 : sumTo term 2 = 10448790 := advance h1 term_1
  have h3 : sumTo term 3 = 15499506 := advance h2 term_2
  have h4 : sumTo term 4 = 20436972 := advance h3 term_3
  have h5 : sumTo term 5 = 25153585 := advance h4 term_4
  have h6 : sumTo term 6 = 29762558 := advance h5 term_5
  have h7 : sumTo term 7 = 34265710 := advance h6 term_6
  have h8 : sumTo term 8 = 38664863 := advance h7 term_7
  have h9 : sumTo term 9 = 42961799 := advance h8 term_8
  have h10 : sumTo term 10 = 47059616 := advance h9 term_9
  have h11 : sumTo term 11 = 51060494 := advance h10 term_10
  have h12 : sumTo term 12 = 54966141 := advance h11 term_11
  have h13 : sumTo term 13 = 58778267 := advance h12 term_12
  have h14 : sumTo term 14 = 62408366 := advance h13 term_13
  have h15 : sumTo term 15 = 65949921 := advance h14 term_14
  have h16 : sumTo term 16 = 69404567 := advance h15 term_15
  have h17 : sumTo term 17 = 72773900 := advance h16 term_16
  have h18 : sumTo term 18 = 75977359 := advance h17 term_17
  have h19 : sumTo term 19 = 78867506 := advance h18 term_18
  have h20 : sumTo term 20 = 81467903 := advance h19 term_19
  have h21 : sumTo term 21 = 83800901 := advance h20 term_20
  have h22 : sumTo term 22 = 85887671 := advance h21 term_21
  have h23 : sumTo term 23 = 87694686 := advance h22 term_22
  have h24 : sumTo term 24 = 89251054 := advance h23 term_23
  have h25 : sumTo term 25 = 90583806 := advance h24 term_24
  have h26 : sumTo term 26 = 91717941 := advance h25 term_25
  have h27 : sumTo term 27 = 92644027 := advance h26 term_26
  have h28 : sumTo term 28 = 93365125 := advance h27 term_27
  have h29 : sumTo term 29 = 93917300 := advance h28 term_28
  have h30 : sumTo term 30 = 94314832 := advance h29 term_29
  have h31 : sumTo term 31 = 94579943 := advance h30 term_30
  have h32 : sumTo term 32 = 94740056 := advance h31 term_31
  have h33 : sumTo term 33 = 94814336 := advance h32 term_32
  have h34 : sumTo term 34 = 94831221 := advance h33 term_33
  exact h34

#print axioms terminalRank
end ProximityGap.ThirdJointHalfTerminal
