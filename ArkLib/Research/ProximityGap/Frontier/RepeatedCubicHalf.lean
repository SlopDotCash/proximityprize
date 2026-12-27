/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# RepeatedCubicHalf

Standalone discriminant-order and parameter checks from `repeated-cubic-half.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.RepeatedCubicHalf

/-- Order lower bounds for the five monomials of the cubic discriminant
`A2^2*A1^2 - 4*A3*A1^3 - 4*A2^3*A0 - 27*A3^2*A0^2 + 18*A3*A2*A1*A0`
when `ord A0 >= 2`, `ord A1 >= 2`, `ord A2 >= 1`, `ord A3 >= 0`. -/
theorem cubic_discriminant_order_floor (o0 o1 o2 o3 : ℕ)
    (h0 : 2 ≤ o0) (h1 : 2 ≤ o1) (h2 : 1 ≤ o2) :
    4 ≤ 2 * o2 + 2 * o1 ∧
    4 ≤ o3 + 3 * o1 ∧
    4 ≤ 3 * o2 + o0 ∧
    4 ≤ 2 * o3 + 2 * o0 ∧
    4 ≤ o3 + o2 + o1 + o0 := by
  omega

/-- Stronger exact term-order bounds: the five discriminant terms have orders at least
`6, 6, 5, 4, 5` respectively. -/
theorem cubic_discriminant_exact_orders (o0 o1 o2 o3 : ℕ)
    (h0 : 2 ≤ o0) (h1 : 2 ≤ o1) (h2 : 1 ≤ o2) :
    6 ≤ 2 * o2 + 2 * o1 ∧
    6 ≤ o3 + 3 * o1 ∧
    5 ≤ 3 * o2 + o0 ∧
    4 ≤ 2 * o3 + 2 * o0 ∧
    5 ≤ o3 + o2 + o1 + o0 := by
  omega

/-- Length-band contradiction: with `L_6(4) = 1`, `g <= 4 + 3 + l + 6 - 1 = 12 + l`,
which contradicts `g >= 13 + l`. -/
theorem contact_contradiction (g l : ℕ) (hlo : g ≤ 12 + l) (hhi : 13 + l ≤ g) : False := by
  omega

/-- Height constraint for the cubic row: `4 * 0.92 <= 3 * 1.42`. -/
theorem cubic_height_constraint :
    (4 : ℚ) * (92 / 100) ≤ 3 * (142 / 100) := by
  norm_num

/-- Agreement parameters `gamma = t - D + 4` for both rows of the verifier table
at `D = 2^29 - 1`. -/
theorem table_gamma_values :
    723225000 - (2 ^ 29 - 1) + 4 = 186354093 ∧
    723236500 - (2 ^ 29 - 1) + 4 = 186365593 := by
  decide

/-- Light column shift: `2243370 - 2231870 = 11500 = 723236500 - 723225000`. -/
theorem light_column_shift :
    2243370 - 2231870 = 723236500 - 723225000 := by
  norm_num

/-- Including Light strictly increases the single Linear charge, and the exact total is
`602753255654021009871739180639129458`. -/
theorem linear_plus_light_gap :
    601901635468271523908032247173255026 < 602753255654021009871739180639129458 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier.RepeatedCubicHalf
