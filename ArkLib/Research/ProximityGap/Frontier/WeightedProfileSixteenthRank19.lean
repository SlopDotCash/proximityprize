/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank18

/-! Kernel values of the local-rank slices 127 through 148 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank19
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_127 : row 127 = 1163574957 := by decide +kernel
private theorem row_128 : row 128 = 1142783102 := by decide +kernel
private theorem row_129 : row 129 = 1122096740 := by decide +kernel
private theorem row_130 : row 130 = 1101428486 := by decide +kernel
private theorem row_131 : row 131 = 1080867918 := by decide +kernel
private theorem row_132 : row 132 = 1060327099 := by decide +kernel
private theorem row_133 : row 133 = 1039896771 := by decide +kernel
private theorem row_134 : row 134 = 1019488427 := by decide +kernel
private theorem row_135 : row 135 = 999193991 := by decide +kernel
private theorem row_136 : row 136 = 978924368 := by decide +kernel
private theorem row_137 : row 137 = 958772682 := by decide +kernel
private theorem row_138 : row 138 = 938649232 := by decide +kernel
private theorem row_139 : row 139 = 918648360 := by decide +kernel
private theorem row_140 : row 140 = 898679741 := by decide +kernel
private theorem row_141 : row 141 = 878838953 := by decide +kernel
private theorem row_142 : row 142 = 859035029 := by decide +kernel
private theorem row_143 : row 143 = 839364801 := by decide +kernel
private theorem row_144 : row 144 = 819736642 := by decide +kernel
private theorem row_145 : row 145 = 800248656 := by decide +kernel
private theorem row_146 : row 146 = 780808538 := by decide +kernel
private theorem row_147 : row 147 = 761515682 := by decide +kernel
private theorem row_148 : row 148 = 742277087 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (127 + a)) 22 = 20905157262 := by
  have h0 : sumTo (fun a => row (127 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (127 + a)) 1 = 1163574957 :=
    advance h0 row_127
  have h2 : sumTo (fun a => row (127 + a)) 2 = 2306358059 :=
    advance h1 row_128
  have h3 : sumTo (fun a => row (127 + a)) 3 = 3428454799 :=
    advance h2 row_129
  have h4 : sumTo (fun a => row (127 + a)) 4 = 4529883285 :=
    advance h3 row_130
  have h5 : sumTo (fun a => row (127 + a)) 5 = 5610751203 :=
    advance h4 row_131
  have h6 : sumTo (fun a => row (127 + a)) 6 = 6671078302 :=
    advance h5 row_132
  have h7 : sumTo (fun a => row (127 + a)) 7 = 7710975073 :=
    advance h6 row_133
  have h8 : sumTo (fun a => row (127 + a)) 8 = 8730463500 :=
    advance h7 row_134
  have h9 : sumTo (fun a => row (127 + a)) 9 = 9729657491 :=
    advance h8 row_135
  have h10 : sumTo (fun a => row (127 + a)) 10 = 10708581859 :=
    advance h9 row_136
  have h11 : sumTo (fun a => row (127 + a)) 11 = 11667354541 :=
    advance h10 row_137
  have h12 : sumTo (fun a => row (127 + a)) 12 = 12606003773 :=
    advance h11 row_138
  have h13 : sumTo (fun a => row (127 + a)) 13 = 13524652133 :=
    advance h12 row_139
  have h14 : sumTo (fun a => row (127 + a)) 14 = 14423331874 :=
    advance h13 row_140
  have h15 : sumTo (fun a => row (127 + a)) 15 = 15302170827 :=
    advance h14 row_141
  have h16 : sumTo (fun a => row (127 + a)) 16 = 16161205856 :=
    advance h15 row_142
  have h17 : sumTo (fun a => row (127 + a)) 17 = 17000570657 :=
    advance h16 row_143
  have h18 : sumTo (fun a => row (127 + a)) 18 = 17820307299 :=
    advance h17 row_144
  have h19 : sumTo (fun a => row (127 + a)) 19 = 18620555955 :=
    advance h18 row_145
  have h20 : sumTo (fun a => row (127 + a)) 20 = 19401364493 :=
    advance h19 row_146
  have h21 : sumTo (fun a => row (127 + a)) 21 = 20162880175 :=
    advance h20 row_147
  have h22 : sumTo (fun a => row (127 + a)) 22 = 20905157262 :=
    advance h21 row_148
  exact h22

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank19
