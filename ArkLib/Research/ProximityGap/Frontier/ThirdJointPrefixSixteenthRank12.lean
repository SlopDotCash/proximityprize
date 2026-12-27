/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 44 through 48 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank12
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_44 : r 44 = 3383248572 := by decide +kernel
private theorem row_45 : r 45 = 3351557748 := by decide +kernel
private theorem row_46 : r 46 = 3319998572 := by decide +kernel
private theorem row_47 : r 47 = 3288570867 := by decide +kernel
private theorem row_48 : r 48 = 3257274454 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 44 49 = 16600650213 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (44 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (44 + k)) 1 = 3383248572 :=
    advance_row h0 row_44
  have h2 : sumTo (fun k => r (44 + k)) 2 = 6734806320 :=
    advance_row h1 row_45
  have h3 : sumTo (fun k => r (44 + k)) 3 = 10054804892 :=
    advance_row h2 row_46
  have h4 : sumTo (fun k => r (44 + k)) 4 = 13343375759 :=
    advance_row h3 row_47
  have h5 : sumTo (fun k => r (44 + k)) 5 = 16600650213 :=
    advance_row h4 row_48
  exact h5

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank12
