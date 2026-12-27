/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 54 through 59 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank14
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_54 : r 54 = 3072370597 := by decide +kernel
private theorem row_55 : r 55 = 3042046638 := by decide +kernel
private theorem row_56 : r 56 = 3011866362 := by decide +kernel
private theorem row_57 : r 57 = 2981830880 := by decide +kernel
private theorem row_58 : r 58 = 2951941349 := by decide +kernel
private theorem row_59 : r 59 = 2922198972 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 54 60 = 17982254798 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (54 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (54 + k)) 1 = 3072370597 :=
    advance_row h0 row_54
  have h2 : sumTo (fun k => r (54 + k)) 2 = 6114417235 :=
    advance_row h1 row_55
  have h3 : sumTo (fun k => r (54 + k)) 3 = 9126283597 :=
    advance_row h2 row_56
  have h4 : sumTo (fun k => r (54 + k)) 4 = 12108114477 :=
    advance_row h3 row_57
  have h5 : sumTo (fun k => r (54 + k)) 5 = 15060055826 :=
    advance_row h4 row_58
  have h6 : sumTo (fun k => r (54 + k)) 6 = 17982254798 :=
    advance_row h5 row_59
  exact h6

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank14
