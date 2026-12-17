/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileEighthRank13

/-! Kernel values of the local-rank slices 160 through 173 at rate 1/8.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileEighthRank14
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileEighthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_160 : row 160 = 58019801 := by decide +kernel
private theorem row_161 : row 161 = 50589573 := by decide +kernel
private theorem row_162 : row 162 = 43559373 := by decide +kernel
private theorem row_163 : row 163 = 37069401 := by decide +kernel
private theorem row_164 : row 164 = 31001090 := by decide +kernel
private theorem row_165 : row 165 = 25496416 := by decide +kernel
private theorem row_166 : row 166 = 20435630 := by decide +kernel
private theorem row_167 : row 167 = 15962502 := by decide +kernel
private theorem row_168 : row 168 = 11956083 := by decide +kernel
private theorem row_169 : row 169 = 8561955 := by decide +kernel
private theorem row_170 : row 170 = 5657951 := by decide +kernel
private theorem row_171 : row 171 = 3391483 := by decide +kernel
private theorem row_172 : row 172 = 1639148 := by decide +kernel
private theorem row_173 : row 173 = 550206 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (160 + a)) 14 = 313890612 := by
  have h0 : sumTo (fun a => row (160 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (160 + a)) 1 = 58019801 :=
    advance h0 row_160
  have h2 : sumTo (fun a => row (160 + a)) 2 = 108609374 :=
    advance h1 row_161
  have h3 : sumTo (fun a => row (160 + a)) 3 = 152168747 :=
    advance h2 row_162
  have h4 : sumTo (fun a => row (160 + a)) 4 = 189238148 :=
    advance h3 row_163
  have h5 : sumTo (fun a => row (160 + a)) 5 = 220239238 :=
    advance h4 row_164
  have h6 : sumTo (fun a => row (160 + a)) 6 = 245735654 :=
    advance h5 row_165
  have h7 : sumTo (fun a => row (160 + a)) 7 = 266171284 :=
    advance h6 row_166
  have h8 : sumTo (fun a => row (160 + a)) 8 = 282133786 :=
    advance h7 row_167
  have h9 : sumTo (fun a => row (160 + a)) 9 = 294089869 :=
    advance h8 row_168
  have h10 : sumTo (fun a => row (160 + a)) 10 = 302651824 :=
    advance h9 row_169
  have h11 : sumTo (fun a => row (160 + a)) 11 = 308309775 :=
    advance h10 row_170
  have h12 : sumTo (fun a => row (160 + a)) 12 = 311701258 :=
    advance h11 row_171
  have h13 : sumTo (fun a => row (160 + a)) 13 = 313340406 :=
    advance h12 row_172
  have h14 : sumTo (fun a => row (160 + a)) 14 = 313890612 :=
    advance h13 row_173
  exact h14

#print axioms block
end ProximityGap.WeightedProfileEighthRank14
