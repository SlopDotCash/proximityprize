/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyCrossedGrid

Standalone exponent and canonical-positivity checks from `paley-crossed-grid.md`.
All statements are proved directly over `Nat` and `Rat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyCrossedGrid

/-- Example exponent comparison at `r = s = 64, h = 9`:
both the crossed-grid bound and direct conditioning give exponent `97`. -/
theorem example_64_exponent :
    2 * 9 + (64 + 64 - 2 * 9) * (2 * 9) / (3 * 9 - 2) = 97 ∧
    64 + 64 * 64 / (2 * 62) = 97 := by
  decide

/-- Example exponent comparison at `r = s = 128, h = 9`:
the crossed-grid bound gives `189`, strictly improving direct conditioning `193`. -/
theorem example_128_exponent :
    2 * 9 + (128 + 128 - 2 * 9) * (2 * 9) / (3 * 9 - 2) = 189 ∧
    128 + 128 * 128 / (2 * 126) = 193 ∧
    189 < 193 := by
  decide

/-- For every `h >= 6`, `theta = 2 * h / (3 * h - 2)` satisfies `2 / 3 < theta <= 3 / 4`. -/
theorem theta_range (h : ℚ) (hh : 6 ≤ h) :
    2 / 3 < 2 * h / (3 * h - 2) ∧ 2 * h / (3 * h - 2) ≤ 3 / 4 := by
  have hden : 0 < 3 * h - 2 := by linarith
  constructor
  · rw [lt_div_iff₀ hden]; linarith
  · rw [div_le_iff₀ hden]; linarith

/-- Canonical divisor coefficient positivity: when `h >= 6`, `theta = 2 * h / (3 * h - 2)`,
and `pi > theta`, we have `(h - 2) * pi - 2 * h * (1 - theta) > 0`. -/
theorem canonical_coeff_positive (h pi : ℚ) (hh : 6 ≤ h)
    (hpi : 2 * h / (3 * h - 2) < pi) :
    0 < (h - 2) * pi - 2 * h * (1 - 2 * h / (3 * h - 2)) := by
  have hden : 0 < 3 * h - 2 := by linarith
  have hmul : (3 * h - 2) * (1 - 2 * h / (3 * h - 2)) = h - 2 := by
    field_simp [ne_of_gt hden]
    ring
  have h1 : 1 - 2 * h / (3 * h - 2) = (h - 2) / (3 * h - 2) := by
    rw [eq_div_iff (ne_of_gt hden)]
    linarith
  rw [h1]
  have hh2 : 0 < h - 2 := by linarith
  have hstep : 2 * h / (3 * h - 2) * (h - 2) < pi * (h - 2) :=
    mul_lt_mul_of_pos_right hpi hh2
  have heq : 2 * h * ((h - 2) / (3 * h - 2)) = 2 * h / (3 * h - 2) * (h - 2) := by ring
  linarith

/-- Union-bound Jacobian coefficient check: `pi * u - 1 >= (pi - 2 * (1 - theta)) * u`
whenever `1 <= 2 * (1 - theta) * u`. -/
theorem jacobian_u_ge_two (pi theta u : ℚ) (hbound : 1 ≤ 2 * (1 - theta) * u) :
    (pi - 2 * (1 - theta)) * u ≤ pi * u - 1 := by
  linarith

/-- Floor additivity step for the grid induction:
`floor(a) + floor(b) <= floor(a + b)` over nonnegative `Nat` numerators with common `d > 0`. -/
theorem floor_add_le (x y d : ℕ) :
    x / d + y / d ≤ (x + y) / d := by
  exact Nat.div_add_div_le_add_div

end ArkLib.Research.ProximityGap.Frontier.PaleyCrossedGrid
