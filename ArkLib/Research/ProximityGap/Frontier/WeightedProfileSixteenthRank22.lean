/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.WeightedProfileSixteenthRank21

/-! Kernel values of the local-rank slices 193 through 208 at rate 1/16.
The chain keeps the largest reductions in separate compilation units. -/
set_option autoImplicit false
namespace ProximityGap.WeightedProfileSixteenthRank22
open ThirdOrderAllWidthLists
set_option maxRecDepth 1000000
open WeightedProfileSixteenthRank0 (row)

private theorem advance {f : ℕ → ℕ} {i a b : ℕ} (prev : sumTo f i = a)
    (next : f i = b) : sumTo f (i + 1) = a + b := by
  rw [sumTo, prev, next]

private theorem row_193 : row 193 = 70349076 := by decide +kernel
private theorem row_194 : row 194 = 62240342 := by decide +kernel
private theorem row_195 : row 195 = 54632606 := by decide +kernel
private theorem row_196 : row 196 = 47410763 := by decide +kernel
private theorem row_197 : row 197 = 40712307 := by decide +kernel
private theorem row_198 : row 198 = 34420987 := by decide +kernel
private theorem row_199 : row 199 = 28676055 := by decide +kernel
private theorem row_200 : row 200 = 23360096 := by decide +kernel
private theorem row_201 : row 201 = 18614138 := by decide +kernel
private theorem row_202 : row 202 = 14319584 := by decide +kernel
private theorem row_203 : row 203 = 10619256 := by decide +kernel
private theorem row_204 : row 204 = 7393357 := by decide +kernel
private theorem row_205 : row 205 = 4786521 := by decide +kernel
private theorem row_206 : row 206 = 2677733 := by decide +kernel
private theorem row_207 : row 207 = 1213457 := by decide +kernel
private theorem row_208 : row 208 = 271442 := by decide +kernel

set_option maxHeartbeats 5000000 in
-- Assemble the individual reductions using the recurrence for the finite sum.
/-- Sum over the indicated block of exponents. -/
theorem block : sumTo (fun a => row (193 + a)) 16 = 421697720 := by
  have h0 : sumTo (fun a => row (193 + a)) 0 = 0 := rfl
  have h1 : sumTo (fun a => row (193 + a)) 1 = 70349076 :=
    advance h0 row_193
  have h2 : sumTo (fun a => row (193 + a)) 2 = 132589418 :=
    advance h1 row_194
  have h3 : sumTo (fun a => row (193 + a)) 3 = 187222024 :=
    advance h2 row_195
  have h4 : sumTo (fun a => row (193 + a)) 4 = 234632787 :=
    advance h3 row_196
  have h5 : sumTo (fun a => row (193 + a)) 5 = 275345094 :=
    advance h4 row_197
  have h6 : sumTo (fun a => row (193 + a)) 6 = 309766081 :=
    advance h5 row_198
  have h7 : sumTo (fun a => row (193 + a)) 7 = 338442136 :=
    advance h6 row_199
  have h8 : sumTo (fun a => row (193 + a)) 8 = 361802232 :=
    advance h7 row_200
  have h9 : sumTo (fun a => row (193 + a)) 9 = 380416370 :=
    advance h8 row_201
  have h10 : sumTo (fun a => row (193 + a)) 10 = 394735954 :=
    advance h9 row_202
  have h11 : sumTo (fun a => row (193 + a)) 11 = 405355210 :=
    advance h10 row_203
  have h12 : sumTo (fun a => row (193 + a)) 12 = 412748567 :=
    advance h11 row_204
  have h13 : sumTo (fun a => row (193 + a)) 13 = 417535088 :=
    advance h12 row_205
  have h14 : sumTo (fun a => row (193 + a)) 14 = 420212821 :=
    advance h13 row_206
  have h15 : sumTo (fun a => row (193 + a)) 15 = 421426278 :=
    advance h14 row_207
  have h16 : sumTo (fun a => row (193 + a)) 16 = 421697720 :=
    advance h15 row_208
  exact h16

#print axioms block
end ProximityGap.WeightedProfileSixteenthRank22
