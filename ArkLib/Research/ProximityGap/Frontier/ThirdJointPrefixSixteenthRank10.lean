/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 36 through 39 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank10
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_36 : r 36 = 3641535072 := by decide +kernel
private theorem row_37 : r 37 = 3608784932 := by decide +kernel
private theorem row_38 : r 38 = 3576167784 := by decide +kernel
private theorem row_39 : r 39 = 3543683467 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 36 40 = 14370171255 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (36 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (36 + k)) 1 = 3641535072 :=
    advance_row h0 row_36
  have h2 : sumTo (fun k => r (36 + k)) 2 = 7250320004 :=
    advance_row h1 row_37
  have h3 : sumTo (fun k => r (36 + k)) 3 = 10826487788 :=
    advance_row h2 row_38
  have h4 : sumTo (fun k => r (36 + k)) 4 = 14370171255 :=
    advance_row h3 row_39
  exact h4

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank10
