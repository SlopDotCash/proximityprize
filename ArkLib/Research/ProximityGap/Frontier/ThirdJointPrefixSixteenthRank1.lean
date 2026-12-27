/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 4 through 6 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank1
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_4 : r 4 = 4760618032 := by decide +kernel
private theorem row_5 : r 5 = 4723539108 := by decide +kernel
private theorem row_6 : r 6 = 4686597272 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 4 7 = 14170754412 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (4 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (4 + k)) 1 = 4760618032 :=
    advance_row h0 row_4
  have h2 : sumTo (fun k => r (4 + k)) 2 = 9484157140 :=
    advance_row h1 row_5
  have h3 : sumTo (fun k => r (4 + k)) 3 = 14170754412 :=
    advance_row h2 row_6
  exact h3

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank1
