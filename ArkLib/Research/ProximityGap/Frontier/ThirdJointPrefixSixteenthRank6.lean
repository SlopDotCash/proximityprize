/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 20 through 23 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank6
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_20 : r 20 = 4183747848 := by decide +kernel
private theorem row_21 : r 21 = 4148849572 := by decide +kernel
private theorem row_22 : r 22 = 4114086592 := by decide +kernel
private theorem row_23 : r 23 = 4079458779 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 20 24 = 16526142791 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (20 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (20 + k)) 1 = 4183747848 :=
    advance_row h0 row_20
  have h2 : sumTo (fun k => r (20 + k)) 2 = 8332597420 :=
    advance_row h1 row_21
  have h3 : sumTo (fun k => r (20 + k)) 3 = 12446684012 :=
    advance_row h2 row_22
  have h4 : sumTo (fun k => r (20 + k)) 4 = 16526142791 :=
    advance_row h3 row_23
  exact h4

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank6
