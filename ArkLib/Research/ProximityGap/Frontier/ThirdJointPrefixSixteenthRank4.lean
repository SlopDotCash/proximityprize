/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 13 through 16 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank4
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_13 : r 13 = 4431834484 := by decide +kernel
private theorem row_14 : r 14 = 4395985692 := by decide +kernel
private theorem row_15 : r 15 = 4360273043 := by decide +kernel
private theorem row_16 : r 16 = 4324696422 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 13 17 = 17512789641 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (13 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (13 + k)) 1 = 4431834484 :=
    advance_row h0 row_13
  have h2 : sumTo (fun k => r (13 + k)) 2 = 8827820176 :=
    advance_row h1 row_14
  have h3 : sumTo (fun k => r (13 + k)) 3 = 13188093219 :=
    advance_row h2 row_15
  have h4 : sumTo (fun k => r (13 + k)) 4 = 17512789641 :=
    advance_row h3 row_16
  exact h4

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank4
