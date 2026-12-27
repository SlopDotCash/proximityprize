/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 87 through 95 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank19
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_87 : r 87 = 2154694990 := by decide +kernel
private theorem row_88 : r 88 = 2129615938 := by decide +kernel
private theorem row_89 : r 89 = 2104659637 := by decide +kernel
private theorem row_90 : r 90 = 2079820067 := by decide +kernel
private theorem row_91 : r 91 = 2055168360 := by decide +kernel
private theorem row_92 : r 92 = 2030622791 := by decide +kernel
private theorem row_93 : r 93 = 2006255293 := by decide +kernel
private theorem row_94 : r 94 = 1981983934 := by decide +kernel
private theorem row_95 : r 95 = 1957881466 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 87 96 = 18500702476 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (87 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (87 + k)) 1 = 2154694990 :=
    advance_row h0 row_87
  have h2 : sumTo (fun k => r (87 + k)) 2 = 4284310928 :=
    advance_row h1 row_88
  have h3 : sumTo (fun k => r (87 + k)) 3 = 6388970565 :=
    advance_row h2 row_89
  have h4 : sumTo (fun k => r (87 + k)) 4 = 8468790632 :=
    advance_row h3 row_90
  have h5 : sumTo (fun k => r (87 + k)) 5 = 10523958992 :=
    advance_row h4 row_91
  have h6 : sumTo (fun k => r (87 + k)) 6 = 12554581783 :=
    advance_row h5 row_92
  have h7 : sumTo (fun k => r (87 + k)) 7 = 14560837076 :=
    advance_row h6 row_93
  have h8 : sumTo (fun k => r (87 + k)) 8 = 16542821010 :=
    advance_row h7 row_94
  have h9 : sumTo (fun k => r (87 + k)) 9 = 18500702476 :=
    advance_row h8 row_95
  exact h9

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank19
