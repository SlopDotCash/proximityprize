/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 60 through 65 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank15
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_60 : r 60 = 2892604998 := by decide +kernel
private theorem row_61 : r 61 = 2863160722 := by decide +kernel
private theorem row_62 : r 62 = 2833867485 := by decide +kernel
private theorem row_63 : r 63 = 2804726674 := by decide +kernel
private theorem row_64 : r 64 = 2775739722 := by decide +kernel
private theorem row_65 : r 65 = 2746908108 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 60 66 = 16917007709 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (60 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (60 + k)) 1 = 2892604998 :=
    advance_row h0 row_60
  have h2 : sumTo (fun k => r (60 + k)) 2 = 5755765720 :=
    advance_row h1 row_61
  have h3 : sumTo (fun k => r (60 + k)) 3 = 8589633205 :=
    advance_row h2 row_62
  have h4 : sumTo (fun k => r (60 + k)) 4 = 11394359879 :=
    advance_row h3 row_63
  have h5 : sumTo (fun k => r (60 + k)) 5 = 14170099601 :=
    advance_row h4 row_64
  have h6 : sumTo (fun k => r (60 + k)) 6 = 16917007709 :=
    advance_row h5 row_65
  exact h6

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank15
