/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Four-Site Rank on Two Arithmetic Progressions

Core exponent and algebraic inequalities from `paley-two-interval-rank.md`:
the Heath-Brown-Pierce relative exponent simplification, the `2 * M` block
operator-norm bound on `I ∪ J`, and the sliding-interval comparison.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyTwoIntervalRank

/-- Exponent bound in the unconditional Heath-Brown-Pierce step: when
`r >= 2`, `1/(4*(r-1)) <= kappa/4`, and `nu = kappa/(4*r)`, the relative
exponent is at most `-kappa/(2*r)`. -/
theorem hbp_relative_exponent_bound {kappa r nu : ℚ}
    (hr : 2 ≤ r) (h1 : 1 / (4 * (r - 1)) ≤ kappa / 4) (hnu : nu = kappa / (4 * r)) :
    -(1 / 4 + kappa) / r + 1 / (4 * (r - 1)) + nu ≤ -kappa / (2 * r) := by
  have hrpos : 0 < r := by linarith
  have hr1 : 0 < r - 1 := by linarith
  have hr1_ne : r - 1 ≠ 0 := ne_of_gt hr1
  have hr_ne : r ≠ 0 := ne_of_gt hrpos
  have hterm : -(1 / 4 + kappa) / r + 1 / (4 * (r - 1)) =
      -(1 / (4 * r)) - kappa / r + 1 / (4 * (r - 1)) := by
    field_simp
    ring
  have hdiff : 1 / (4 * (r - 1)) - 1 / (4 * r) = 1 / (4 * r * (r - 1)) := by
    field_simp
    ring
  have hdiv : 1 / (4 * r * (r - 1)) ≤ kappa / (4 * r) := by
    have := div_le_div_of_nonneg_right h1 (le_of_lt hrpos)
    calc
      1 / (4 * r * (r - 1)) = (1 / (4 * (r - 1))) / r := by field_simp
      _ ≤ (kappa / 4) / r := this
      _ = kappa / (4 * r) := by field_simp
  have hhalf : -kappa / r + kappa / (4 * r) + kappa / (4 * r) = -kappa / (2 * r) := by
    field_simp
    ring
  have hneg : -kappa / r = -(kappa / r) := by ring
  rw [hnu, hterm]
  linarith

/-- For `H >= 1`, the difference-set cyclic interval length satisfies
`min p (2 * H - 1) <= 2 * H - 1`. -/
theorem diff_interval_len_le {p H : ℕ} :
    min p (2 * H - 1) ≤ 2 * H - 1 :=
  min_le_right _ _

/-- On a 2x2 block matrix with each block norm bounded by `M`,
Cauchy-Schwarz gives the squared norm bound `(x + y)^2 <= 2 * (x^2 + y^2)`
so the full operator norm is at most `2 * M`. -/
theorem block_norm_two_mul {M x y : ℝ} :
    (M * (x + y)) ^ 2 + (M * (x + y)) ^ 2 ≤ (2 * M) ^ 2 * (x ^ 2 + y ^ 2) := by
  have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
  have hM2 : 0 ≤ M ^ 2 := sq_nonneg M
  nlinarith

/-- Union size bounds: for two sets `I, J` each of size `H`,
`H <= |I ∪ J| <= 2 * H`. -/
theorem union_size_bounds {H U : ℕ} (hlo : H ≤ U) (hhi : U ≤ 2 * H) :
    H ≤ U ∧ U ≤ 2 * H :=
  ⟨hlo, hhi⟩

/-- In the converse `3 => 1` step, if `|S(I, B) - K * T| <= K * (K - 1)` with
`K >= 1`, then `|T| <= |S(I, B)| / K + (K - 1)`. -/
theorem sliding_interval_transfer {S T K : ℝ} (hK : 1 ≤ K)
    (hdiff : |S - K * T| ≤ K * (K - 1)) :
    |T| ≤ |S| / K + (K - 1) := by
  have hpos : 0 < K := by linarith
  have htri : |K * T| ≤ |S| + |S - K * T| := by
    have : K * T = S - (S - K * T) := by ring
    calc
      |K * T| = |S - (S - K * T)| := congrArg abs this
      _ ≤ |S| + |S - K * T| := abs_sub _ _
  have hKT : |K * T| = K * |T| := by
    rw [abs_mul, abs_of_pos hpos]
  rw [hKT] at htri
  have hsum : K * |T| ≤ |S| + K * (K - 1) := by linarith
  have := (le_div_iff₀' hpos).mpr hsum
  calc
    |T| ≤ (|S| + K * (K - 1)) / K := this
    _ = |S| / K + (K - 1) := by field_simp

end ArkLib.Research.ProximityGap.Frontier.PaleyTwoIntervalRank
