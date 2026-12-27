/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 24 through 26 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank7
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_24 : r 24 = 4044966002 := by decide +kernel
private theorem row_25 : r 25 = 4010608128 := by decide +kernel
private theorem row_26 : r 26 = 3976385022 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 24 27 = 12031959152 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (24 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (24 + k)) 1 = 4044966002 :=
    advance_row h0 row_24
  have h2 : sumTo (fun k => r (24 + k)) 2 = 8055574130 :=
    advance_row h1 row_25
  have h3 : sumTo (fun k => r (24 + k)) 3 = 12031959152 :=
    advance_row h2 row_26
  exact h3

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank7
