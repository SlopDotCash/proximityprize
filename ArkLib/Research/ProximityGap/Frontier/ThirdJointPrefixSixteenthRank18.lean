/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 79 through 86 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank18
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_79 : r 79 = 2360513722 := by decide +kernel
private theorem row_80 : r 80 = 2334219622 := by decide +kernel
private theorem row_81 : r 81 = 2308101329 := by decide +kernel
private theorem row_82 : r 82 = 2282151735 := by decide +kernel
private theorem row_83 : r 83 = 2256363868 := by decide +kernel
private theorem row_84 : r 84 = 2230730892 := by decide +kernel
private theorem row_85 : r 85 = 2205246107 := by decide +kernel
private theorem row_86 : r 86 = 2179902949 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 79 87 = 18157230224 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (79 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (79 + k)) 1 = 2360513722 :=
    advance_row h0 row_79
  have h2 : sumTo (fun k => r (79 + k)) 2 = 4694733344 :=
    advance_row h1 row_80
  have h3 : sumTo (fun k => r (79 + k)) 3 = 7002834673 :=
    advance_row h2 row_81
  have h4 : sumTo (fun k => r (79 + k)) 4 = 9284986408 :=
    advance_row h3 row_82
  have h5 : sumTo (fun k => r (79 + k)) 5 = 11541350276 :=
    advance_row h4 row_83
  have h6 : sumTo (fun k => r (79 + k)) 6 = 13772081168 :=
    advance_row h5 row_84
  have h7 : sumTo (fun k => r (79 + k)) 7 = 15977327275 :=
    advance_row h6 row_85
  have h8 : sumTo (fun k => r (79 + k)) 8 = 18157230224 :=
    advance_row h7 row_86
  exact h8

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank18
