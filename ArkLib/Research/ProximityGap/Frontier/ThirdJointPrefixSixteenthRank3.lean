/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 10 through 12 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank3
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_10 : r 10 = 4540198838 := by decide +kernel
private theorem row_11 : r 11 = 4503940947 := by decide +kernel
private theorem row_12 : r 12 = 4467819532 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 10 13 = 13511959317 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (10 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (10 + k)) 1 = 4540198838 :=
    advance_row h0 row_10
  have h2 : sumTo (fun k => r (10 + k)) 2 = 9044139785 :=
    advance_row h1 row_11
  have h3 : sumTo (fun k => r (10 + k)) 3 = 13511959317 :=
    advance_row h2 row_12
  exact h3

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank3
