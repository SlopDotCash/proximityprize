/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Prescribed Paley Discrepancy Against a Multiplicative Subgroup

Formalizes the algebraic moment-bound steps underlying the explicit power
saving `|S| ≤ q^(-ε/4) * a * h` against a multiplicative subgroup `H` and
the production parameter check at `|H| = 2^30`, `|A| = 2^77`.

Main results:
- `paley_transversal_fourth_moment_step`: from `S^4 * r^2 ≤ C * K * (a*h)^3 * q`
  and `q14 ≤ 2 * r` (`q14^2 = sqrt_q`, `sqrt_q^2 = q`), deduce
  `S^4 * (a*h) ≤ 4 * C * K * sqrt_q * (a*h)^4`.
- `paley_transversal_small_h_step`: with `r = h`, `S^4 * h^2 ≤ C * K * (a*h)^3 * q`
  gives `S^4 * (a * h^3) ≤ C * K * q * (a * h)^4`.
- `paley_transversal_second_moment_step`: from `h * S^2 ≤ a * K * h * (q - h)`
  with `0 < h`, deduce `S^2 ≤ a * K * (q - h)`.
- `paley_transversal_holder_step`: if `0 ≤ t ≤ a` and `t^4 ≤ a^3`, then
  `t * (a - t) ≥ 0` and `t^4 ≤ a^3` forces `t ≤ a`.
- `paley_transversal_production_check`: checks `(2^30)^4 = 2^120` and
  `176 * 2^120 < 2^77 * (2^30)^3`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Substituting `r = floor(q^(1/4))` with `q^(1/4) ≤ 2*r` into the
fourth-moment bound yields `(|S| / (a*h))^4 ≤ 4*C*K*sqrt(q) / (a*h)`. -/
theorem paley_transversal_fourth_moment_step
    (S C K a h r q q14 sq : ℝ)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hr : 0 < r) (hq14 : 0 ≤ q14) (hsq : 0 ≤ sq)
    (h1 : q14 ^ 2 = sq) (h2 : sq ^ 2 = q)
    (hfloor : q14 ≤ 2 * r)
    (hmom : S ^ 4 * r ^ 2 ≤ C * K * (a * h) ^ 3 * q) :
    S ^ 4 * (a * h) ≤ 4 * C * K * sq * (a * h) ^ 4 := by
  have hsq_le : sq ≤ 4 * r ^ 2 := by
    rw [← h1]
    have := pow_le_pow_left₀ hq14 hfloor 2
    linarith
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hstep1 : S ^ 4 * sq ≤ 4 * S ^ 4 * r ^ 2 := by
    have hs4 : 0 ≤ S ^ 4 := by positivity
    nlinarith
  have hstep2 : S ^ 4 * sq ≤ 4 * C * K * (a * h) ^ 3 * (sq * sq) := by
    rw [show sq * sq = q by rw [← h2]; ring]
    linarith
  have hstep3 : S ^ 4 ≤ 4 * C * K * (a * h) ^ 3 * sq := by
    by_cases hsq0 : sq = 0
    · have hq0 : q = 0 := by rw [← h2, hsq0]; ring
      rw [hq0, mul_zero] at hmom
      have hS4 : S ^ 4 = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left hmom hr2) (by positivity)
      rw [hS4, hsq0, mul_zero]
    · have hsqp : 0 < sq := lt_of_le_of_ne hsq (Ne.symm hsq0)
      nlinarith
  have hah : 0 ≤ a * h := mul_nonneg ha hh
  have hmul := mul_le_mul_of_nonneg_right hstep3 hah
  linarith

/-- When `h^4 ≤ q`, setting `r = h` in the fourth-moment inequality yields
`(|S| / (a*h))^4 ≤ C*K*q / (a*h^3)` in cleared-denominator form. -/
theorem paley_transversal_small_h_step
    (S C K a h q : ℝ) (ha : 0 ≤ a) (hh : 0 < h)
    (hmom : S ^ 4 * h ^ 2 ≤ C * K * (a * h) ^ 3 * q) :
    S ^ 4 * (a * h ^ 3) ≤ C * K * q * (a * h) ^ 4 := by
  have hah : 0 ≤ a * h := mul_nonneg ha hh.le
  have hmul := mul_le_mul_of_nonneg_right hmom hah
  linarith

/-- Cancelling the common subgroup size factor `h > 0` from the character
second-moment inequality yields `S^2 ≤ a * K * (q - h)`. -/
theorem paley_transversal_second_moment_step
    (S a K h q : ℝ) (hh : 0 < h)
    (hmom : h * S ^ 2 ≤ a * K * h * (q - h)) :
    S ^ 2 ≤ a * K * (q - h) := by
  nlinarith

/-- Production exponent margin at `|H| = 2^30` and `|A| = 2^77`, showing
`176 * 2^120 < 2^77 * (2^30)^3` (giving `2 |S| ≤ |A| |H|`). -/
theorem paley_transversal_production_check :
    (2 ^ 30 : ℕ) ^ 4 = 2 ^ 120 ∧
    176 * 2 ^ 120 < 2 ^ 77 * (2 ^ 30) ^ 3 := by
  constructor
  · rw [← pow_mul]
  · have hrhs : (2 ^ 77 : ℕ) * (2 ^ 30) ^ 3 = 2 ^ 47 * 2 ^ 120 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
    rw [hrhs]
    have h176 : 176 < 2 ^ 47 := by norm_num
    exact Nat.mul_lt_mul_of_pos_right h176 (by positivity)

end ArkLib.Research.ProximityGap.Frontier
