/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 40 through 43 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank11
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_40 : r 40 = 3511331818 := by decide +kernel
private theorem row_41 : r 41 = 3479112672 := by decide +kernel
private theorem row_42 : r 42 = 3447025862 := by decide +kernel
private theorem row_43 : r 43 = 3415071219 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 40 44 = 13852541571 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (40 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (40 + k)) 1 = 3511331818 :=
    advance_row h0 row_40
  have h2 : sumTo (fun k => r (40 + k)) 2 = 6990444490 :=
    advance_row h1 row_41
  have h3 : sumTo (fun k => r (40 + k)) 3 = 10437470352 :=
    advance_row h2 row_42
  have h4 : sumTo (fun k => r (40 + k)) 4 = 13852541571 :=
    advance_row h3 row_43
  exact h4

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank11
