/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 120 through 138 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank22
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_120 : r 120 = 1386604682 := by decide +kernel
private theorem row_121 : r 121 = 1364751045 := by decide +kernel
private theorem row_122 : r 122 = 1342915931 := by decide +kernel
private theorem row_123 : r 123 = 1321185448 := by decide +kernel
private theorem row_124 : r 124 = 1299472399 := by decide +kernel
private theorem row_125 : r 125 = 1277863981 := by decide +kernel
private theorem row_126 : r 126 = 1256272502 := by decide +kernel
private theorem row_127 : r 127 = 1234786266 := by decide +kernel
private theorem row_128 : r 128 = 1213317068 := by decide +kernel
private theorem row_129 : r 129 = 1191954337 := by decide +kernel
private theorem row_130 : r 130 = 1170609337 := by decide +kernel
private theorem row_131 : r 131 = 1149372640 := by decide +kernel
private theorem row_132 : r 132 = 1128154961 := by decide +kernel
private theorem row_133 : r 133 = 1107048033 := by decide +kernel
private theorem row_134 : r 134 = 1085962004 := by decide +kernel
private theorem row_135 : r 135 = 1064989786 := by decide +kernel
private theorem row_136 : r 136 = 1044040942 := by decide +kernel
private theorem row_137 : r 137 = 1023209581 := by decide +kernel
private theorem row_138 : r 138 = 1002404663 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 120 139 = 22664915606 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (120 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (120 + k)) 1 = 1386604682 :=
    advance_row h0 row_120
  have h2 : sumTo (fun k => r (120 + k)) 2 = 2751355727 :=
    advance_row h1 row_121
  have h3 : sumTo (fun k => r (120 + k)) 3 = 4094271658 :=
    advance_row h2 row_122
  have h4 : sumTo (fun k => r (120 + k)) 4 = 5415457106 :=
    advance_row h3 row_123
  have h5 : sumTo (fun k => r (120 + k)) 5 = 6714929505 :=
    advance_row h4 row_124
  have h6 : sumTo (fun k => r (120 + k)) 6 = 7992793486 :=
    advance_row h5 row_125
  have h7 : sumTo (fun k => r (120 + k)) 7 = 9249065988 :=
    advance_row h6 row_126
  have h8 : sumTo (fun k => r (120 + k)) 8 = 10483852254 :=
    advance_row h7 row_127
  have h9 : sumTo (fun k => r (120 + k)) 9 = 11697169322 :=
    advance_row h8 row_128
  have h10 : sumTo (fun k => r (120 + k)) 10 = 12889123659 :=
    advance_row h9 row_129
  have h11 : sumTo (fun k => r (120 + k)) 11 = 14059732996 :=
    advance_row h10 row_130
  have h12 : sumTo (fun k => r (120 + k)) 12 = 15209105636 :=
    advance_row h11 row_131
  have h13 : sumTo (fun k => r (120 + k)) 13 = 16337260597 :=
    advance_row h12 row_132
  have h14 : sumTo (fun k => r (120 + k)) 14 = 17444308630 :=
    advance_row h13 row_133
  have h15 : sumTo (fun k => r (120 + k)) 15 = 18530270634 :=
    advance_row h14 row_134
  have h16 : sumTo (fun k => r (120 + k)) 16 = 19595260420 :=
    advance_row h15 row_135
  have h17 : sumTo (fun k => r (120 + k)) 17 = 20639301362 :=
    advance_row h16 row_136
  have h18 : sumTo (fun k => r (120 + k)) 18 = 21662510943 :=
    advance_row h17 row_137
  have h19 : sumTo (fun k => r (120 + k)) 19 = 22664915606 :=
    advance_row h18 row_138
  exact h19

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank22
