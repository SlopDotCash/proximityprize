/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 7 through 9 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank2
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_7 : r 7 = 4649792427 := by decide +kernel
private theorem row_8 : r 8 = 4613124474 := by decide +kernel
private theorem row_9 : r 9 = 4576593312 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 7 10 = 13839510213 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (7 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (7 + k)) 1 = 4649792427 :=
    advance_row h0 row_7
  have h2 : sumTo (fun k => r (7 + k)) 2 = 9262916901 :=
    advance_row h1 row_8
  have h3 : sumTo (fun k => r (7 + k)) 3 = 13839510213 :=
    advance_row h2 row_9
  exact h3

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank2
