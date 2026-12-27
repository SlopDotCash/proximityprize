/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 72 through 78 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank17
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_72 : r 72 = 2549570170 := by decide +kernel
private theorem row_73 : r 73 = 2522040024 := by decide +kernel
private theorem row_74 : r 74 = 2494680597 := by decide +kernel
private theorem row_75 : r 75 = 2467493828 := by decide +kernel
private theorem row_76 : r 76 = 2440481702 := by decide +kernel
private theorem row_77 : r 77 = 2413646250 := by decide +kernel
private theorem row_78 : r 78 = 2386989549 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 72 79 = 17274902120 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (72 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (72 + k)) 1 = 2549570170 :=
    advance_row h0 row_72
  have h2 : sumTo (fun k => r (72 + k)) 2 = 5071610194 :=
    advance_row h1 row_73
  have h3 : sumTo (fun k => r (72 + k)) 3 = 7566290791 :=
    advance_row h2 row_74
  have h4 : sumTo (fun k => r (72 + k)) 4 = 10033784619 :=
    advance_row h3 row_75
  have h5 : sumTo (fun k => r (72 + k)) 5 = 12474266321 :=
    advance_row h4 row_76
  have h6 : sumTo (fun k => r (72 + k)) 6 = 14887912571 :=
    advance_row h5 row_77
  have h7 : sumTo (fun k => r (72 + k)) 7 = 17274902120 :=
    advance_row h6 row_78
  exact h7

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank17
