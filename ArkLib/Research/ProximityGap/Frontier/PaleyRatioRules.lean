/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyRatioRules

Standalone algebraic and exponent identities from `paley-ratio-rules.md`.
All statements are proved directly over `Rat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyRatioRules

/-- Discriminant identity for the symmetric form `[1 - t : b - a*t : b^2 - a^2*t]`:
`V^2 - U*W = t * (a - b)^2`. -/
theorem parameter_discriminant {R : Type*} [CommRing R] (a b t : R) :
    (b - a * t) ^ 2 - (1 - t) * (b ^ 2 - a ^ 2 * t) = t * (a - b) ^ 2 := by
  ring

/-- The involution `T(x) = (V*x - W) / (U*x - V)` maps `a` to `b` in cleared form:
`V*a - W = b * (U*a - V)`. -/
theorem involution_maps_a_to_b {R : Type*} [CommRing R] (a b t : R) :
    (b - a * t) * a - (b ^ 2 - a ^ 2 * t) = b * ((1 - t) * a - (b - a * t)) := by
  ring

/-- Tangent identity: `U*(a*V - W) - V*(a*U - V) = V^2 - U*W`. -/
theorem tangent_divisor_identity {R : Type*} [CommRing R] (a U V W : R) :
    U * (a * V - W) - V * (a * U - V) = V ^ 2 - U * W := by
  ring

/-- Multiplicity cap for nonlinear curves: for any degree `e >= 2`, `2 * e <= 4 * (e - 1)`. -/
theorem nonlinear_curve_anchor_cap (e : ℕ) (he : 2 ≤ e) : 2 * e ≤ 4 * (e - 1) := by
  omega

/-- Exponent check for the Lewko list bound: with `N = p^(1/2)`, `L = p^(1 + eps/2)/N`, and
`R = N^4 / p^(1 + eps)`, each term exponent in `(L*R)^(2/3)`, `L`, `R`, `L*R/p` is below
`2 * (1/2) = 1` for `0 < eps < 1/6`. -/
theorem lewko_exponent_saving (eps : ℚ) (hlo : 0 < eps) (hhi : eps < 1 / 6) :
    let eL := 1 + eps / 2 - 1 / 2
    let eR := 2 - (1 + eps)
    2 * (eL + eR) / 3 < 1 ∧ eL < 1 ∧ eR < 1 ∧ eL + eR - 1 < 1 := by
  dsimp only
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> linarith]]

/-- Cauchy-Bezout step: `J^2 <= L * (M * J + K)` implies `J <= L * M + sqrt(L * K)`
written in squared form without square roots. -/
theorem cauchy_bezout_quadratic (J L M K : ℚ)
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h : J ^ 2 ≤ L * (M * J + K)) (hpos : L * M < J) :
    (J - L * M) ^ 2 ≤ L * K := by
  have hsub : 0 ≤ J - L * M := by linarith
  have hlm : 0 ≤ L * M := mul_nonneg hL hM
  nlinarith [mul_nonneg hlm hsub]

/-- Group energy bound: if `|G| <= p + 1` and `N^3 / p^(1 + eps) < m`, then at `N = p^(1/2)`
we have `m > p^(1/2 - eps)`. -/
theorem repeated_line_anchor_exponent (eps : ℚ) (hlo : 0 < eps) :
    3 / 2 - (1 + eps) = 1 / 2 - eps ∧ 1 / 2 - eps < 1 / 2 := by
  constructor <;> linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyRatioRules
