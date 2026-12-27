/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ThirdJointPrefixSat

/-! # Kernel-checked prefix rows 96 through 106 at Sixteenth joint cap -/
set_option autoImplicit false
namespace ProximityGap.ThirdJointPrefixSixteenthRank20
open ThirdJointPrefixSat ThirdOrderAllWidthLists
set_option maxRecDepth 1000000

private abbrev r (l : ℕ) : ℕ := rowFast 526 631 271 132 394 34848 l

private theorem row_96 : r 96 = 1933865732 := by decide +kernel
private theorem row_97 : r 97 = 1910010321 := by decide +kernel
private theorem row_98 : r 98 = 1886232833 := by decide +kernel
private theorem row_99 : r 99 = 1862607712 := by decide +kernel
private theorem row_100 : r 100 = 1839052297 := by decide +kernel
private theorem row_101 : r 101 = 1815641905 := by decide +kernel
private theorem row_102 : r 102 = 1792293596 := by decide +kernel
private theorem row_103 : r 103 = 1769083578 := by decide +kernel
private theorem row_104 : r 104 = 1745928614 := by decide +kernel
private theorem row_105 : r 105 = 1722905821 := by decide +kernel
private theorem row_106 : r 106 = 1699931647 := by decide +kernel

set_option maxHeartbeats 5000000 in
theorem block : rowBlock 526 631 271 132 394 34848 96 107 = 19977554056 := by
  unfold rowBlock
  have h0 : sumTo (fun k => r (96 + k)) 0 = 0 := rfl
  have h1 : sumTo (fun k => r (96 + k)) 1 = 1933865732 :=
    advance_row h0 row_96
  have h2 : sumTo (fun k => r (96 + k)) 2 = 3843876053 :=
    advance_row h1 row_97
  have h3 : sumTo (fun k => r (96 + k)) 3 = 5730108886 :=
    advance_row h2 row_98
  have h4 : sumTo (fun k => r (96 + k)) 4 = 7592716598 :=
    advance_row h3 row_99
  have h5 : sumTo (fun k => r (96 + k)) 5 = 9431768895 :=
    advance_row h4 row_100
  have h6 : sumTo (fun k => r (96 + k)) 6 = 11247410800 :=
    advance_row h5 row_101
  have h7 : sumTo (fun k => r (96 + k)) 7 = 13039704396 :=
    advance_row h6 row_102
  have h8 : sumTo (fun k => r (96 + k)) 8 = 14808787974 :=
    advance_row h7 row_103
  have h9 : sumTo (fun k => r (96 + k)) 9 = 16554716588 :=
    advance_row h8 row_104
  have h10 : sumTo (fun k => r (96 + k)) 10 = 18277622409 :=
    advance_row h9 row_105
  have h11 : sumTo (fun k => r (96 + k)) 11 = 19977554056 :=
    advance_row h10 row_106
  exact h11

#print axioms block
end ProximityGap.ThirdJointPrefixSixteenthRank20
