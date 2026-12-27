/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 66 through 71 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank16
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_66 : r 66 = 2718233357 := by decide +kernel
private theorem row_67 : r 67 = 2689717040 := by decide +kernel
private theorem row_68 : r 68 = 2661360774 := by decide +kernel
private theorem row_69 : r 69 = 2633166222 := by decide +kernel
private theorem row_70 : r 70 = 2605135093 := by decide +kernel
private theorem row_71 : r 71 = 2577269142 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 66 72 = 15884881628 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (66 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (66 + k)) 1 = 2718233357 :=
    advance_row h0 row_66
  have h2 : sumTo (fun k => r (66 + k)) 2 = 5407950397 :=
    advance_row h1 row_67
  have h3 : sumTo (fun k => r (66 + k)) 3 = 8069311171 :=
    advance_row h2 row_68
  have h4 : sumTo (fun k => r (66 + k)) 4 = 10702477393 :=
    advance_row h3 row_69
  have h5 : sumTo (fun k => r (66 + k)) 5 = 13307612486 :=
    advance_row h4 row_70
  have h6 : sumTo (fun k => r (66 + k)) 6 = 15884881628 :=
    advance_row h5 row_71
  exact h6

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank16
