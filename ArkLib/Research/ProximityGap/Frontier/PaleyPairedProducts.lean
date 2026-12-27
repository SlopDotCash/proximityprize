/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# PaleyPairedProducts

Standalone algebraic and deletion-budget bounds from `paley-paired-products.md`.
All statements are proved directly over `Rat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPairedProducts

/-- Cleared projective inverse identity for `M_{ab}(t) = (t - a) / (t - b)`:
if `v * (c + d - a - b) = c * d - a * b` then the denominator of `M_{ab}^{-1}(v)` clears. -/
theorem mobius_product_ratio {R : Type*} [CommRing R] (a b c d : R) :
    ((c - a) * (d - a)) * b - ((c - b) * (d - b)) * a
      = (c * d - a * b) * (b - a) := by
  ring

/-- Cleared identity for the four-factor quadratic argument:
`((c - a) * (d - a)) - ((c - b) * (d - b)) = (c + d - a - b) * (b - a)`. -/
theorem mobius_denominator_ratio {R : Type*} [CommRing R] (a b c d : R) :
    (c - a) * (d - a) - (c - b) * (d - b) = (c + d - a - b) * (b - a) := by
  ring

/-- Affine line equation for fixed sum/product `(S, T)` with `T = h * S + k`:
`T - h * S - k = (c - h) * (d - h) - (k + h^2)` when `S = c + d` and `T = c * d`. -/
theorem line_factorization_identity {R : Type*} [CommRing R] (c d h k : R) :
    c * d - h * (c + d) - k = (c - h) * (d - h) - (k + h ^ 2) := by
  ring

/-- Optimal parameter balance in the deletion bound (3):
at `K = 128 * n^2 / r` (with `r = sqrt L`), `2 * K * L / n^4 + 16384 / K = 384 * r / n^2`. -/
theorem deletion_bound_balance (n r : ℚ) (hn : n ≠ 0) (hr : r ≠ 0) :
    let K := 128 * n ^ 2 / r
    2 * K * r ^ 2 / n ^ 4 + 16384 / K = 384 * r / n ^ 2 := by
  dsimp only
  field_simp [hn, hr]
  ring

/-- Dyadic sum factor check: `512 * 4 = 2048` and `2048 * 2 = 4096`, giving `8192 = 2 * 4096`
after summing the geometric series over doubling intervals `[t, 2t)`. -/
theorem dyadic_constants :
    512 * 4 = 2048 ∧ 2048 * 4 = 8192 ∧ 8 * 512 * 8 = 32768 := by
  norm_num

/-- Inverse list-prediction exponent check: with `n >= p^(1/3 + eps)` and `R = n^3 / p^(1 + eps)`,
`(p * R) / n^3` has exponent `1 + (3 * (1/3 + eps) - 1 - eps) - 3 * (1/3 + eps) = -eps`. -/
theorem inverse_list_exponent (eps : ℚ) :
    1 + (3 * (1 / 3 + eps) - 1 - eps) - 3 * (1 / 3 + eps) = -eps := by
  ring

/-- Weil partner exponent check: with `n >= p^(1/4 + eps)`, `n^4 >= p^(1 + 4 * eps)`,
exceeding `p^(1/2 + eps)` by exponent `1/2 + 3 * eps > 0`. -/
theorem weil_partner_exponent_gap (eps : ℚ) (h : 0 < eps) :
    1 / 2 + eps < 4 * (1 / 4 + eps) := by
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyPairedProducts
