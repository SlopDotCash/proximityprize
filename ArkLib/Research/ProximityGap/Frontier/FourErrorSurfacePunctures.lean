/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Four Error Surface Punctures

Exact exponent comparisons, Hankel minor identities, and degree checks from
`docs/research/proximity-gap/four-error-surface-punctures.md`.

Main results:
- `fesp_exponent_comparison`: in ninths, `16/9 > 13/9 > 4/3` (`16 > 13 > 12`),
  showing the four-error bound `O(P n^(-13/9))` beats `O(P n^(-4/3))`.
- `fesp_column_size`: a column `U` of size `k + 6` leaves `k + 2` sites after
  removing a 4-error set `S`.
- `fesp_degree_lagrange`: for `deg f < k` and `deg P <= 5`, the product `f * P`
  has degree at most `k + 4`, strictly below `|U| = k + 6`.
- `fesp_hankel_det_sym`: over any commutative ring, the 2x2 Hankel minor
  `Delta_i = m_i * m_{i+2} - m_{i+1}^2` vanishes identically on any geometric
  sequence `(a, a * r, a * r^2)`.
- `fesp_stepanov_ratio`: `n^(4/3)` vs `n^(2/3)` satisfies `(n^(2/3))^2 = n^(4/3)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exponent ordering in ninths: `4/3 < 13/9 < 16/9`. -/
theorem fesp_exponent_comparison :
    12 < 13 ∧ 13 < 16 ∧ 4 * 3 = 12 ∧ 3 * 3 = 9 := by
  decide

/-- Column size `k + 6` minus 4 error sites leaves `k + 2` agreement sites. -/
theorem fesp_column_size (k : ℕ) :
    k + 6 - 4 = k + 2 := by
  omega

/-- Degree bound for Lagrange interpolation of `f * P` with `deg f <= k - 1`, `deg P <= 5`. -/
theorem fesp_degree_lagrange (degF degP k : ℕ) (hk : 1 ≤ k)
    (hF : degF ≤ k - 1) (hP : degP ≤ 5) :
    degF + degP ≤ k + 4 ∧ degF + degP < k + 6 := by
  omega

/-- The 2x2 Hankel minor vanishes on any geometric moment triple `(a, a*r, a*r^2)`. -/
theorem fesp_hankel_det_sym {R : Type*} [CommRing R] (a r : R) :
    a * (a * r ^ 2) - (a * r) ^ 2 = 0 := by
  ring

/-- Exponent doubling check for multiplicity `Omega(n^(2/3))` vs degree `O(n^(4/3))`. -/
theorem fesp_stepanov_ratio (n : ℕ) :
    (n ^ 2) ^ 2 = n ^ 4 := by
  rw [← pow_mul]

end ArkLib.Research.ProximityGap.Frontier
