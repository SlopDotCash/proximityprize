/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 49 through 53 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank13
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_49 : r 49 = 3226109972 := by decide +kernel
private theorem row_50 : r 50 = 3195082653 := by decide +kernel
private theorem row_51 : r 51 = 3164194152 := by decide +kernel
private theorem row_52 : r 52 = 3133445350 := by decide +kernel
private theorem row_53 : r 53 = 3102837174 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 49 54 = 15821669301 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (49 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (49 + k)) 1 = 3226109972 :=
    advance_row h0 row_49
  have h2 : sumTo (fun k => r (49 + k)) 2 = 6421192625 :=
    advance_row h1 row_50
  have h3 : sumTo (fun k => r (49 + k)) 3 = 9585386777 :=
    advance_row h2 row_51
  have h4 : sumTo (fun k => r (49 + k)) 4 = 12718832127 :=
    advance_row h3 row_52
  have h5 : sumTo (fun k => r (49 + k)) 5 = 15821669301 :=
    advance_row h4 row_53
  exact h5

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank13
