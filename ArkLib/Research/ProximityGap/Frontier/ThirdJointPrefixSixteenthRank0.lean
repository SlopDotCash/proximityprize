/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 0 through 3 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank0
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_0 : r 0 = 4910306478 := by decide +kernel
private theorem row_1 : r 1 = 4872678272 := by decide +kernel
private theorem row_2 : r 2 = 4835187522 := by decide +kernel
private theorem row_3 : r 3 = 4797834139 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 0 4 = 19416006411 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (0 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (0 + k)) 1 = 4910306478 :=
    advance_row h0 row_0
  have h2 : sumTo (fun k => r (0 + k)) 2 = 9782984750 :=
    advance_row h1 row_1
  have h3 : sumTo (fun k => r (0 + k)) 3 = 14618172272 :=
    advance_row h2 row_2
  have h4 : sumTo (fun k => r (0 + k)) 4 = 19416006411 :=
    advance_row h3 row_3
  exact h4

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank0
