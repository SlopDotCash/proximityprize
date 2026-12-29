/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Codimension Two Jets

Exact obstruction-table parameters, agreement-count conversions, and degree/weight
monotonicity relations from `docs/research/proximity-gap/codimension-two-jets.md`.

Main results:
- `ctj_table_agreements`: exact agreement counts `A = n - E` at `n = 2^30` for
  all four rates (`1/2, 1/4, 1/8, 1/16`) strictly exceed `D = k - 1`.
- `ctj_multiplicity_bounds`: required multiplicities `(30, 32, 39, 37)` satisfy
  `30 <= mult <= 39`.
- `ctj_degree_weight_ratios`: for each reported `(d_max, w_max)` pair in the table,
  `w_max < d_max` and `d_max <= 3 * w_max`.
- `ctj_product_degree_sum`: if the sum of total degrees of `r` distinct
  obstructing factors is at most `d_max`, then each factor has degree at most `d_max`.
- `ctj_weight_monotonicity`: derivative weight `w <= d_max` is preserved under
  factorization `w1 + w2 = w`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact agreement counts `n - E` at `n = 2^30` strictly exceed `D = k - 1`. -/
theorem ctj_table_agreements :
    let n : ℕ := 2 ^ 30
    (n - 349771139 = 723970685 ∧ n / 2 - 1 < 723970685) ∧
    (n - 598338898 = 475402926 ∧ n / 4 - 1 < 475402926) ∧
    (n - 761205828 = 312535996 ∧ n / 8 - 1 < 312535996) ∧
    (n - 866772171 = 206969653 ∧ n / 16 - 1 < 206969653) := by
  norm_num

/-- Required multiplicities lie in `[30, 39]`. -/
theorem ctj_multiplicity_bounds :
    (30 : ℕ) ≤ 30 ∧ 30 ≤ 32 ∧ 32 ≤ 37 ∧ 37 ≤ 39 := by
  decide

/-- Degree-vs-weight ratios for all four table rows satisfy `w < d <= 3 * w`. -/
theorem ctj_degree_weight_ratios :
    (53 < 103 ∧ 103 ≤ 3 * 53) ∧
    (68 < 128 ∧ 128 ≤ 3 * 68) ∧
    (83 < 168 ∧ 168 ≤ 3 * 83) ∧
    (100 < 235 ∧ 235 ≤ 3 * 100) := by
  decide

/-- Bounding the degree sum of distinct factors bounds each individual factor. -/
theorem ctj_product_degree_sum {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (dmax : ℕ)
    (hsum : ∑ i ∈ s, deg i ≤ dmax) (i : ι) (hi : i ∈ s) :
    deg i ≤ dmax := by
  exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi) hsum

/-- Derivative weight cap is preserved under additive factorization. -/
theorem ctj_weight_monotonicity (w1 w2 w wmax : ℕ)
    (hfac : w1 + w2 = w) (hcap : w ≤ wmax) :
    w1 ≤ wmax ∧ w2 ≤ wmax := by
  omega

end ArkLib.Research.ProximityGap.Frontier
