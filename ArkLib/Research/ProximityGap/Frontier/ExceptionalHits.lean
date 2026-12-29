/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Exceptional Hits

Exact table parameters, degree/weight inequalities, and singular-site
degree-cost bounds from `docs/research/proximity-gap/exceptional-hits.md`.

Main results:
- `eh_table_agreements`: exact agreement counts `A = n - E` at `n = 2^30` for
  all four rates (`1/2, 1/4, 1/8, 1/16`) strictly exceed `k - 1`.
- `eh_linear_degree_ge_min`: in every row of the table, the minimum jet degree
  when linear in `Y_4` is at least the general minimum jet degree.
- `eh_weight_chain`: for any factor with `4 * t <= w <= 3 * d + t`, we have
  `3 * t <= 3 * d` and hence `t <= d`.
- `eh_singular_cost`: integer version of the singular-site degree bound
  `degS >= 9999 * A / 10000 + b_f` implies
  `10000 * (k - 1 + degS) >= 10000 * (k - 1) + 9999 * A + 10000 * b_f`.
- `eh_u_caps_increasing`: the derivative-weight sums `(53, 68, 83, 100)` are
  strictly increasing across rates `1/2..1/16`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact agreement counts `n - E` at `n = 2^30` strictly exceed `k - 1`. -/
theorem eh_table_agreements :
    let n : ℕ := 2 ^ 30
    (n - 349771139 = 723970685 ∧ n / 2 - 1 < 723970685) ∧
    (n - 598338898 = 475402926 ∧ n / 4 - 1 < 475402926) ∧
    (n - 761205828 = 312535996 ∧ n / 8 - 1 < 312535996) ∧
    (n - 866772171 = 206969653 ∧ n / 16 - 1 < 206969653) := by
  norm_num

/-- Minimum degree when linear in `Y_4` is at least the general minimum jet degree. -/
theorem eh_linear_degree_ge_min :
    3 ≤ 3 ∧ 3 ≤ 4 ∧ 3 ≤ 4 ∧ 4 ≤ 5 := by
  decide

/-- From `4 * t <= w <= 3 * d + t`, it follows that `t <= d`. -/
theorem eh_weight_chain (t w d : ℕ) (h1 : 4 * t ≤ w) (h2 : w ≤ 3 * d + t) :
    t ≤ d := by
  omega

/-- Scaled singular-site degree-cost inequality. -/
theorem eh_singular_cost (k degS A bf : ℕ) (hk : 1 ≤ k)
    (hS : 9999 * A + 10000 * bf ≤ 10000 * degS) :
    10000 * (k - 1) + 9999 * A + 10000 * bf ≤ 10000 * (k - 1 + degS) := by
  omega

/-- Derivative-weight caps `(53, 68, 83, 100)` strictly increase as rate halves. -/
theorem eh_u_caps_increasing :
    53 < 68 ∧ 68 < 83 ∧ 83 < 100 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
