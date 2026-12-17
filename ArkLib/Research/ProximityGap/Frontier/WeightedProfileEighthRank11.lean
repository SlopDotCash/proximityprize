/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank10

/-! Kernel values of the local-rank slices 94 through 115 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank11
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_94 : row 94 = 1150908620 := by decide +kernel
private theorem row_95 : row 95 = 1129825236 := by decide +kernel
private theorem row_96 : row 96 = 1108761225 := by decide +kernel
private theorem row_97 : row 97 = 1087808277 := by decide +kernel
private theorem row_98 : row 98 = 1066876733 := by decide +kernel
private theorem row_99 : row 99 = 1046059465 := by decide +kernel
private theorem row_100 : row 100 = 1025266226 := by decide +kernel
private theorem row_101 : row 101 = 1004591088 := by decide +kernel
private theorem row_102 : row 102 = 983943198 := by decide +kernel
private theorem row_103 : row 103 = 963417846 := by decide +kernel
private theorem row_104 : row 104 = 942923555 := by decide +kernel
private theorem row_105 : row 105 = 922556851 := by decide +kernel
private theorem row_106 : row 106 = 902225615 := by decide +kernel
private theorem row_107 : row 107 = 882027627 := by decide +kernel
private theorem row_108 : row 108 = 861870108 := by decide +kernel
private theorem row_109 : row 109 = 841852110 := by decide +kernel
private theorem row_110 : row 110 = 821880176 := by decide +kernel
private theorem row_111 : row 111 = 802054648 := by decide +kernel
private theorem row_112 : row 112 = 782281373 := by decide +kernel
private theorem row_113 : row 113 = 762662001 := by decide +kernel
private theorem row_114 : row 114 = 743101665 := by decide +kernel
private theorem row_115 : row 115 = 723703341 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (94 + a)) 22 = 20556596984 := by
  have h0 : sumTo (fun a => row (94 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (94 + a)) 1 = 1150908620 :=
    advance h0 row_94
  have h2 : sumTo (fun a => row (94 + a)) 2 = 2280733856 :=
    advance h1 row_95
  have h3 : sumTo (fun a => row (94 + a)) 3 = 3389495081 :=
    advance h2 row_96
  have h4 : sumTo (fun a => row (94 + a)) 4 = 4477303358 :=
    advance h3 row_97
  have h5 : sumTo (fun a => row (94 + a)) 5 = 5544180091 :=
    advance h4 row_98
  have h6 : sumTo (fun a => row (94 + a)) 6 = 6590239556 :=
    advance h5 row_99
  have h7 : sumTo (fun a => row (94 + a)) 7 = 7615505782 :=
    advance h6 row_100
  have h8 : sumTo (fun a => row (94 + a)) 8 = 8620096870 :=
    advance h7 row_101
  have h9 : sumTo (fun a => row (94 + a)) 9 = 9604040068 :=
    advance h8 row_102
  have h10 : sumTo (fun a => row (94 + a)) 10 = 10567457914 :=
    advance h9 row_103
  have h11 : sumTo (fun a => row (94 + a)) 11 = 11510381469 :=
    advance h10 row_104
  have h12 : sumTo (fun a => row (94 + a)) 12 = 12432938320 :=
    advance h11 row_105
  have h13 : sumTo (fun a => row (94 + a)) 13 = 13335163935 :=
    advance h12 row_106
  have h14 : sumTo (fun a => row (94 + a)) 14 = 14217191562 :=
    advance h13 row_107
  have h15 : sumTo (fun a => row (94 + a)) 15 = 15079061670 :=
    advance h14 row_108
  have h16 : sumTo (fun a => row (94 + a)) 16 = 15920913780 :=
    advance h15 row_109
  have h17 : sumTo (fun a => row (94 + a)) 17 = 16742793956 :=
    advance h16 row_110
  have h18 : sumTo (fun a => row (94 + a)) 18 = 17544848604 :=
    advance h17 row_111
  have h19 : sumTo (fun a => row (94 + a)) 19 = 18327129977 :=
    advance h18 row_112
  have h20 : sumTo (fun a => row (94 + a)) 20 = 19089791978 :=
    advance h19 row_113
  have h21 : sumTo (fun a => row (94 + a)) 21 = 19832893643 :=
    advance h20 row_114
  have h22 : sumTo (fun a => row (94 + a)) 22 = 20556596984 :=
    advance h21 row_115
  exact h22

#print axioms block
end ProximityGap.WeightedProfileEighthRank11
