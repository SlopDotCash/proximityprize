/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Prescribed Rational Projective Sets Averaged Over Primes

Core algebraic and Cauchy-Schwarz inequalities from
`paley-rational-prime-average.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyRationalPrimeAverage

/-- Scaling `D * y^2 = r * (A * r + B) * (E * r + G)` by `c = D * A * E`
with `X = c * r` and `Y = c * D * y` yields the full two-torsion Weierstrass
form `Y^2 = X * (X + D * E * B) * (X + D * A * G)`. -/
theorem quartic_twist_weierstrass {K : Type*} [CommRing K]
    (D A B E G r y : K) (h : D * y ^ 2 = r * (A * r + B) * (E * r + G)) :
    let c := D * A * E
    let X := c * r
    let Y := c * D * y
    Y ^ 2 = X * (X + D * E * B) * (X + D * A * G) := by
  dsimp
  have h1 : (D * A * E * D * y) ^ 2 = (D * A * E) ^ 2 * D * (D * y ^ 2) := by ring
  rw [h1, h]
  ring

/-- Distinctness of the three two-torsion roots `0, -D*E*B, -D*A*G` when
`D, A, B, E, G != 0` and `A * G != B * E`. -/
theorem weierstrass_roots_distinct {K : Type*} [Field K]
    {D A B E G : K}
    (hD : D ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0) (hG : G ≠ 0)
    (hdet : A * G ≠ B * E) :
    -D * E * B ≠ 0 ∧ -D * A * G ≠ 0 ∧ -D * E * B ≠ -D * A * G := by
  refine ⟨?_, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD) hE) hB
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hD) hA) hG
  · intro heq
    apply hdet
    have : D * (A * G - B * E) = 0 := by linear_combination heq
    have hzero : A * G - B * E = 0 := (mul_eq_zero.mp this).resolve_left hD
    linear_combination hzero

/-- Cauchy-Schwarz inequality bounding rectangle squareclass multiplicity:
for `N1^2 <= b^2 * (6 * a * N1 + a^4 * b * S)`, completing the square gives
`(N1 - 3 * a * b^2)^2 <= 9 * a^2 * b^4 + a^4 * b^3 * S`. -/
theorem rectangle_multiplicity_bound {N1 a b S : ℝ}
    (h : N1 ^ 2 ≤ b ^ 2 * (6 * a * N1 + a ^ 4 * b * S)) :
    (N1 - 3 * a * b ^ 2) ^ 2 ≤ 9 * a ^ 2 * b ^ 4 + a ^ 4 * b ^ 3 * S := by
  nlinarith

/-- Union-bound condition for a library of `O(P^lam)` pairs:
`lam + 8 * delta < eps / (2 * k)` implies `0 < eps / (2 * k) - lam - 8 * delta`. -/
theorem library_union_exponent_pos {lam delta eps k : ℚ}
    (h : lam + 8 * delta < eps / (2 * k)) :
    0 < eps / (2 * k) - lam - 8 * delta := by
  linarith

/-- Exponent range check for the truncation parameter `eta = eps / (2 * k)`:
for `0 < eps <= 1` and `k >= 2`, we have `0 < eta <= 1 / 4`. -/
theorem truncation_eta_in_range {eps k : ℚ}
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hk : 2 ≤ k) :
    0 < eps / (2 * k) ∧ eps / (2 * k) ≤ 1 / 4 := by
  have hkpos : 0 < 2 * k := by linarith
  constructor
  · exact div_pos heps0 hkpos
  · rw [div_le_div_iff₀ hkpos (by norm_num)]
    linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyRationalPrimeAverage
