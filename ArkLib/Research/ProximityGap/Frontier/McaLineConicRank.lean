/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# McaLineConicRank

Standalone algebraic and recurrence checks from `mca-line-conic-rank.md`.
All statements are proved directly over `Nat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.McaLineConicRank

/-- Parametrization of the nonsingular conic `Q = u * (v + w) - v^2`:
at `(u, v, w) = (r^2, r * s, s^2 - r * s)`, `Q = 0`. -/
theorem conic_parametrization_vanishes {R : Type*} [CommRing R] (r s : R) :
    r ^ 2 * (r * s + (s ^ 2 - r * s)) - (r * s) ^ 2 = 0 := by
  ring

/-- On the parametrization, `E = u - v + w` becomes `(r - s)^2`. -/
theorem conic_E_is_square {R : Type*} [CommRing R] (r s : R) :
    r ^ 2 - r * s + (s ^ 2 - r * s) = (r - s) ^ 2 := by
  ring

/-- Residual validity check for rule 5: if `c >= 1` and `b + c <= 2 * t - 1`
with `t >= 1`, then `b + (c - 1) <= 2 * (t - 1)`. -/
theorem rule5_residual_bc (t b c : ℕ) (ht : 1 ≤ t) (hc : 1 ≤ c)
    (hbc : b + c ≤ 2 * t - 1) :
    b + (c - 1) ≤ 2 * (t - 1) := by
  omega

/-- Residual validity check for rule 5 on the `(a, b)` pair:
when `a >= 2`, `a + b <= 2 * t` implies `(a - 2) + b <= 2 * (t - 1)`. -/
theorem rule5_residual_ab_ge2 (t a b : ℕ) (ht : 1 ≤ t) (ha : 2 ≤ a)
    (hab : a + b ≤ 2 * t) :
    (a - 2) + b ≤ 2 * (t - 1) := by
  omega

/-- Line restriction dimension bound: when `b <= 2 * t` and
`a + (c + 1) / 2 <= min t (2 * t - b)`, `(b - t) + a + (c + 1) / 2 <= t`. -/
theorem line_restriction_pos (t a b c : ℕ) (hb : b ≤ 2 * t)
    (hfail : a + (c + 1) / 2 ≤ min t (2 * t - b)) :
    (b - t) + a + (c + 1) / 2 ≤ t := by
  omega

/-- Drop identity for rule 5: `(t + 2) * (t + 1) / 2 - (t + 1) * t / 2 = t + 1`. -/
theorem homogeneous_dim_drop (t : ℕ) :
    (t + 2) * (t + 1) / 2 - (t + 1) * t / 2 = t + 1 := by
  have hd1 : 2 ∣ (t + 2) * (t + 1) := Nat.even_mul_pred_self (t + 2) |>.two_dvd
  have hd2 : 2 ∣ (t + 1) * t := Nat.even_mul_pred_self (t + 1) |>.two_dvd
  have h1 : 2 * ((t + 2) * (t + 1) / 2) = (t + 2) * (t + 1) := Nat.mul_div_cancel' hd1
  have h2 : 2 * ((t + 1) * t / 2) = (t + 1) * t := Nat.mul_div_cancel' hd2
  have hle : (t + 1) * t / 2 ≤ (t + 2) * (t + 1) / 2 := Nat.div_le_div_right (by nlinarith)
  zify [hle] at h1 h2 ⊢
  linarith

end ArkLib.Research.ProximityGap.Frontier.McaLineConicRank
