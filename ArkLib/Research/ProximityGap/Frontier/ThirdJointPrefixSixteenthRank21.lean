/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 107 through 119 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank21
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_107 : r 107 = 1677084136 := by decide +kernel
private theorem row_108 : r 108 = 1654279403 := by decide +kernel
private theorem row_109 : r 109 = 1631596437 := by decide +kernel
private theorem row_110 : r 110 = 1608951002 := by decide +kernel
private theorem row_111 : r 111 = 1586423050 := by decide +kernel
private theorem row_112 : r 112 = 1563927976 := by decide +kernel
private theorem row_113 : r 113 = 1541546713 := by decide +kernel
private theorem row_114 : r 114 = 1519194269 := by decide +kernel
private theorem row_115 : r 115 = 1496952576 := by decide +kernel
private theorem row_116 : r 116 = 1474736237 := by decide +kernel
private theorem row_117 : r 117 = 1452628201 := by decide +kernel
private theorem row_118 : r 118 = 1430542648 := by decide +kernel
private theorem row_119 : r 119 = 1408563562 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 107 120 = 20046426210 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (107 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (107 + k)) 1 = 1677084136 :=
    advance_row h0 row_107
  have h2 : sumTo (fun k => r (107 + k)) 2 = 3331363539 :=
    advance_row h1 row_108
  have h3 : sumTo (fun k => r (107 + k)) 3 = 4962959976 :=
    advance_row h2 row_109
  have h4 : sumTo (fun k => r (107 + k)) 4 = 6571910978 :=
    advance_row h3 row_110
  have h5 : sumTo (fun k => r (107 + k)) 5 = 8158334028 :=
    advance_row h4 row_111
  have h6 : sumTo (fun k => r (107 + k)) 6 = 9722262004 :=
    advance_row h5 row_112
  have h7 : sumTo (fun k => r (107 + k)) 7 = 11263808717 :=
    advance_row h6 row_113
  have h8 : sumTo (fun k => r (107 + k)) 8 = 12783002986 :=
    advance_row h7 row_114
  have h9 : sumTo (fun k => r (107 + k)) 9 = 14279955562 :=
    advance_row h8 row_115
  have h10 : sumTo (fun k => r (107 + k)) 10 = 15754691799 :=
    advance_row h9 row_116
  have h11 : sumTo (fun k => r (107 + k)) 11 = 17207320000 :=
    advance_row h10 row_117
  have h12 : sumTo (fun k => r (107 + k)) 12 = 18637862648 :=
    advance_row h11 row_118
  have h13 : sumTo (fun k => r (107 + k)) 13 = 20046426210 :=
    advance_row h12 row_119
  exact h13

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank21
