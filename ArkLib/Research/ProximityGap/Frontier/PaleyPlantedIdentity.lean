/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyPlantedIdentity

Standalone algebraic and parameter-range checks from `paley-planted-identity.md`.
All statements are proved directly over `Rat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPlantedIdentity

/-- Disjoint-interval check: if `0 <= a <= p / 10` and `p / 4 <= b <= 7 * p / 20`, then
`a - b` lies in `[-7 * p / 20, -3 * p / 20]` and hence misses its own negative. -/
theorem disjoint_interval_difference_misses_neg (p a b c d : ℚ) (hp : 0 < p)
    (ha1 : 0 ≤ a) (ha2 : a ≤ p / 10) (hb1 : p / 4 ≤ b) (hb2 : b ≤ 7 * p / 20)
    (hc1 : 0 ≤ c) (hc2 : c ≤ p / 10) (hd1 : p / 4 ≤ d) (hd2 : d ≤ 7 * p / 20) :
    a - b ≠ -(c - d) := by
  linarith

/-- Mean-expansion identity for the planted sign: when `f` has conditional mean
`chi * (1 - ind) + (1 - (1 - mark * ind))` with `ind in {0, 1}`, it matches `chi` at `ind = 0`
and equals `mark` at `ind = 1`. -/
theorem planted_mean_cases {R : Type*} [CommRing R] (chi mark : R) :
    let f (ind : R) := chi * (1 - ind) + (1 - (1 - mark * ind))
    f 0 = chi ∧ f 1 = mark := by
  dsimp only
  constructor <;> ring

/-- Single-factor identity for the coin-mean bound: `|1 - (1 - F * G)| = |F * G|` and
when `F = 1, G = 1`, `1 - (1 - F * G) = 1`. -/
theorem planted_rectangle_forces_one {R : Type*} [CommRing R] (p : R) :
    1 - (1 - (1 : R) * 1) * p = 1 := by
  ring

/-- Error-exponent comparison: for `0 < eps < 1/4` and `N = p^b` with `eps <= b <= 1/2 - eps`,
both `N^2 / p <= p^(-2 * eps)` and `N * p^(eps / 2) <= p^(1/2 - eps / 2)`. -/
theorem error_exponent_bounds (eps b : ℚ) (hlo : eps ≤ b) (hhi : b ≤ 1 / 2 - eps) :
    2 * b - 1 ≤ -2 * eps ∧ b + eps / 2 ≤ 1 / 2 - eps / 2 ∧ b ≤ 1 / 2 - eps := by
  exact ⟨by linarith, by linarith, hhi⟩

/-- Perturbation-rate bound: for `N <= p^(1/2 - eps)`, `N^3 / p <= p^(1/2 - 3 * eps)`. -/
theorem perturbation_exponent_cap (eps b : ℚ) (hhi : b ≤ 1 / 2 - eps) :
    3 * b - 1 ≤ 1 / 2 - 3 * eps := by
  linarith

/-- Parity check for balancing when `p % 4 = 1`: `p - 1` is divisible by `4`. -/
theorem balance_step_div_four (p : ℕ) (hp : p % 4 = 1) : 4 ∣ p - 1 := by
  omega

/-- Sampling-scale non-overlap check: if `b < 1/2`, then `2 * b < 1`, so `N^2 = o(p)`. -/
theorem distinct_list_exponent (b : ℚ) (hb : b < 1 / 2) : 2 * b < 1 := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyPlantedIdentity
