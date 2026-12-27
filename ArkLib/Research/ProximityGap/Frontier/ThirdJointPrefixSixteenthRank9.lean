/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 31 through 35 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank9
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_31 : r 31 = 3807286147 := by decide +kernel
private theorem row_32 : r 32 = 3773868702 := by decide +kernel
private theorem row_33 : r 33 = 3740585024 := by decide +kernel
private theorem row_34 : r 34 = 3707434962 := by decide +kernel
private theorem row_35 : r 35 = 3674418363 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 31 36 = 18703593198 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (31 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (31 + k)) 1 = 3807286147 :=
    advance_row h0 row_31
  have h2 : sumTo (fun k => r (31 + k)) 2 = 7581154849 :=
    advance_row h1 row_32
  have h3 : sumTo (fun k => r (31 + k)) 3 = 11321739873 :=
    advance_row h2 row_33
  have h4 : sumTo (fun k => r (31 + k)) 4 = 15029174835 :=
    advance_row h3 row_34
  have h5 : sumTo (fun k => r (31 + k)) 5 = 18703593198 :=
    advance_row h4 row_35
  exact h5

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank9
