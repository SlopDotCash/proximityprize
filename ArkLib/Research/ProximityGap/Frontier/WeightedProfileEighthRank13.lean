/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank12

/-! Kernel values of the local-rank slices 138 through 159 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank13
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_138 : row 138 = 319106583 := by decide +kernel
private theorem row_139 : row 139 = 303961395 := by decide +kernel
private theorem row_140 : row 140 = 289017476 := by decide +kernel
private theorem row_141 : row 141 = 274396678 := by decide +kernel
private theorem row_142 : row 142 = 259992248 := by decide +kernel
private theorem row_143 : row 143 = 245927616 := by decide +kernel
private theorem row_144 : row 144 = 232095045 := by decide +kernel
private theorem row_145 : row 145 = 218619561 := by decide +kernel
private theorem row_146 : row 146 = 205392425 := by decide +kernel
private theorem row_147 : row 147 = 192540277 := by decide +kernel
private theorem row_148 : row 148 = 179953358 := by decide +kernel
private theorem row_149 : row 149 = 167759940 := by decide +kernel
private theorem row_150 : row 150 = 155849226 := by decide +kernel
private theorem row_151 : row 151 = 144351138 := by decide +kernel
private theorem row_152 : row 152 = 133153823 := by decide +kernel
private theorem row_153 : row 153 = 122388871 := by decide +kernel
private theorem row_154 : row 154 = 111943355 := by decide +kernel
private theorem row_155 : row 155 = 101950551 := by decide +kernel
private theorem row_156 : row 156 = 92296440 := by decide +kernel
private theorem row_157 : row 157 = 83116002 := by decide +kernel
private theorem row_158 : row 158 = 74294108 := by decide +kernel
private theorem row_159 : row 159 = 65967460 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (138 + a)) 22 = 3974073576 := by
  have h0 : sumTo (fun a => row (138 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (138 + a)) 1 = 319106583 :=
    advance h0 row_138
  have h2 : sumTo (fun a => row (138 + a)) 2 = 623067978 :=
    advance h1 row_139
  have h3 : sumTo (fun a => row (138 + a)) 3 = 912085454 :=
    advance h2 row_140
  have h4 : sumTo (fun a => row (138 + a)) 4 = 1186482132 :=
    advance h3 row_141
  have h5 : sumTo (fun a => row (138 + a)) 5 = 1446474380 :=
    advance h4 row_142
  have h6 : sumTo (fun a => row (138 + a)) 6 = 1692401996 :=
    advance h5 row_143
  have h7 : sumTo (fun a => row (138 + a)) 7 = 1924497041 :=
    advance h6 row_144
  have h8 : sumTo (fun a => row (138 + a)) 8 = 2143116602 :=
    advance h7 row_145
  have h9 : sumTo (fun a => row (138 + a)) 9 = 2348509027 :=
    advance h8 row_146
  have h10 : sumTo (fun a => row (138 + a)) 10 = 2541049304 :=
    advance h9 row_147
  have h11 : sumTo (fun a => row (138 + a)) 11 = 2721002662 :=
    advance h10 row_148
  have h12 : sumTo (fun a => row (138 + a)) 12 = 2888762602 :=
    advance h11 row_149
  have h13 : sumTo (fun a => row (138 + a)) 13 = 3044611828 :=
    advance h12 row_150
  have h14 : sumTo (fun a => row (138 + a)) 14 = 3188962966 :=
    advance h13 row_151
  have h15 : sumTo (fun a => row (138 + a)) 15 = 3322116789 :=
    advance h14 row_152
  have h16 : sumTo (fun a => row (138 + a)) 16 = 3444505660 :=
    advance h15 row_153
  have h17 : sumTo (fun a => row (138 + a)) 17 = 3556449015 :=
    advance h16 row_154
  have h18 : sumTo (fun a => row (138 + a)) 18 = 3658399566 :=
    advance h17 row_155
  have h19 : sumTo (fun a => row (138 + a)) 19 = 3750696006 :=
    advance h18 row_156
  have h20 : sumTo (fun a => row (138 + a)) 20 = 3833812008 :=
    advance h19 row_157
  have h21 : sumTo (fun a => row (138 + a)) 21 = 3908106116 :=
    advance h20 row_158
  have h22 : sumTo (fun a => row (138 + a)) 22 = 3974073576 :=
    advance h21 row_159
  exact h22

#print axioms block
end ProximityGap.WeightedProfileEighthRank13
