/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 17 through 19 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank5
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_17 : r 17 = 4289255712 := by decide +kernel
private theorem row_18 : r 18 = 4253950794 := by decide +kernel
private theorem row_19 : r 19 = 4218781547 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 17 20 = 12761988053 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (17 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (17 + k)) 1 = 4289255712 :=
    advance_row h0 row_17
  have h2 : sumTo (fun k => r (17 + k)) 2 = 8543206506 :=
    advance_row h1 row_18
  have h3 : sumTo (fun k => r (17 + k)) 3 = 12761988053 :=
    advance_row h2 row_19
  exact h3

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank5
