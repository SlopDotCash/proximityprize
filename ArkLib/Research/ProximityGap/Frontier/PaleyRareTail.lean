/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# A Converse for the Paley Exceptional-Set Count

Core algebraic and exponent inequalities from `paley-rare-tail.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyRareTail

/-- For `s, t >= 0` with `s * t >= K`, AM-GM gives `s + t >= 2 * sqrt K`,
expressed here without square roots as `4 * K <= (s + t)^2`. -/
theorem am_gm_sum_from_product {s t K : ℝ} (hprod : K ≤ s * t) :
    4 * K ≤ (s + t) ^ 2 := by
  nlinarith [sq_nonneg (s - t)]

/-- Single-threshold equivalence lower size check: if `C(U, V) <= B` and
`s * t * C(U, V) >= d * L^2` with `B > 0`, then `s * t >= d * L^2 / B`. -/
theorem product_size_lower_bound {s t C B d L : ℝ}
    (hB : 0 < B) (hC : C ≤ B) (hst : 0 ≤ s * t)
    (hcut : d * L ^ 2 ≤ s * t * C) :
    d * L ^ 2 / B ≤ s * t := by
  rw [div_le_iff₀ hB]
  calc
    d * L ^ 2 ≤ s * t * C := hcut
    _ ≤ s * t * B := mul_le_mul_of_nonneg_left hC hst

/-- Exponent identity in the range check `12 * tau <= d`: since
`tau = p^(-eps / 100)` and `d = p^(-eps / 200) = sqrt tau`, we have
`d^2 = tau`. -/
theorem threshold_equals_sqrt_tau {d tau : ℝ} (hd : 0 ≤ d) (h : d ^ 2 = tau) :
    d = Real.sqrt tau := by
  rw [← h, Real.sqrt_sq hd]

/-- In the equivalence `s + t >= 2 * (d * L^2 / B)^(1/2)`, squaring the lower
bound matches the paper's `s + t >> p^(gamma/2) * L * sqrt d`. -/
theorem sum_lower_bound_sq {s t d L B : ℝ}
    (hprod : d * L ^ 2 / B ≤ s * t) :
    4 * d * L ^ 2 / B ≤ (s + t) ^ 2 := by
  have h1 := am_gm_sum_from_product hprod
  have h2 : 4 * d * L ^ 2 / B = 4 * (d * L ^ 2 / B) := by ring
  linarith

/-- For the exponent arithmetic at `tau = d^2`, the seed-catalogue loss
satisfies `d - 6 * tau >= d / 2` whenever `d <= 1 / 12`. -/
theorem seed_loss_at_most_half {d : ℚ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 12) :
    d / 2 ≤ d - 6 * d ^ 2 := by
  nlinarith

end ArkLib.Research.ProximityGap.Frontier.PaleyRareTail
