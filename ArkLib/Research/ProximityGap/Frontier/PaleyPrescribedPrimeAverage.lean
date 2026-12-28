/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Prescribed Integer Sets Over Almost Every Prime

Exact algebraic identities and exponent bounds from
`paley-prescribed-prime-average.md`: the difference-of-squares factorization
for square pairs, the Pell-unit separation bound, the cubefree Burgess
exponent condition, and the full-interval exponent window.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyPrescribedPrimeAverage

/-- When `(x - t) * (x - u) = z^2`, factoring gives
`(2x - t - u - 2z) * (2x - t - u + 2z) = (t - u)^2`. -/
theorem square_pair_factorization (x t u z : ℤ) (h : (x - t) * (x - u) = z ^ 2) :
    (2 * x - t - u - 2 * z) * (2 * x - t - u + 2 * z) = (t - u) ^ 2 := by
  nlinarith

/-- Setting `U = 2t - x - y`, `V = 2z`, and `k = x - y`, the relation
`(t - x) * (t - y) = D * z^2` implies `U^2 - D * V^2 = k^2`. -/
theorem squarefree_part_pell_form (x y t z D : ℤ)
    (h : (t - x) * (t - y) = D * z ^ 2) :
    (2 * t - x - y) ^ 2 - D * (2 * z) ^ 2 = (x - y) ^ 2 := by
  nlinarith

/-- The norm-one quotient numerator in `Z[sqrt D]` satisfies exact norm
multiplicativity when `u^2 - D * v^2 = N` and `u'^2 - D * v'^2 = N`. -/
theorem pell_quotient_norm (u v u' v' D N : ℤ)
    (h1 : u ^ 2 - D * v ^ 2 = N) (h2 : u' ^ 2 - D * v' ^ 2 = N) :
    (u * u' - D * v * v') ^ 2 - D * (u' * v - u * v') ^ 2 = N ^ 2 := by
  have : (u * u' - D * v * v') ^ 2 - D * (u' * v - u * v') ^ 2 =
      (u ^ 2 - D * v ^ 2) * (u' ^ 2 - D * v' ^ 2) := by ring
  rw [this, h1, h2]
  ring

/-- For `c > 0`, `r >= 2`, and `c * r > 1 - c`, the Burgess exponent
`c / r - (1 - c) / r^2` is strictly positive. -/
theorem burgess_exponent_pos {c r : ℚ} (hr : 0 < r) (hcr : 1 - c < c * r) :
    0 < c / r - (1 - c) / r ^ 2 := by
  have h1 : c / r - (1 - c) / r ^ 2 = (c * r - (1 - c)) / r ^ 2 := by
    field_simp
  rw [h1]
  exact div_pos (by linarith) (sq_pos_of_pos hr)

/-- For `0 < eta <= 1/4` and `eps >= 2 * eta`, the truncated distinct-image
saving `(min eps (1 - eta) - eta) / 2` strictly exceeds `eta / 8`. -/
theorem distinct_image_saving_bound {eta eps : ℚ}
    (hpos : 0 < eta) (hhi : eta ≤ 1 / 4) (heps : 2 * eta ≤ eps) :
    eta / 8 < (min eps (1 - eta) - eta) / 2 := by
  have hmin : 2 * eta ≤ min eps (1 - eta) := by
    refine le_min heps ?_
    linarith
  linarith

/-- For a real number `e > 1`, `e - e⁻¹ >= 2` implies `e >= 1 + sqrt 2 > 2`,
giving the factor-of-two separation of distinct norm-one absolute values. -/
theorem unit_gap_factor_two {e : ℝ} (he : 1 < e) (hgap : 2 ≤ e - e⁻¹) :
    2 < e := by
  have hpos : 0 < e := by linarith
  have hinv : 0 < e⁻¹ := inv_pos.mpr hpos
  linarith

end ArkLib.Research.ProximityGap.Frontier.PaleyPrescribedPrimeAverage
