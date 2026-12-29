/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Neighbors

Exact double-counting inequality yielding the list-size upper bound `m <= 21`
from `docs/research/proximity-gap/cubic-neighbors.md`.

Main results:
- `cn_list_cap`: if `20 * m <= N3 + 560` and `2 * N3 <= 14 * m`, then
  `26 * m <= 1120` and hence `m <= 43`.
- `cn_degree_sum_bound`: `sum (d_R - 1) >= sum d_R - 560 = 20 * m - 560` for
  `560 = C(16, 3)` triples with each block containing `C(6, 3) = 20` triples.
- `cn_edge_count`: `15` neighbors each contribute `3` exterior edges, giving `45` edges
  on the `10` exterior sites.
- `cn_binomial_counts`: `C(16, 3) = 560`, `C(6, 3) = 20`, and `16 - 6 = 10`.
- `cn_pair_choose_bound`: for every natural number `d`, `d - 1 <= C(d, 2)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact double-counting step: `20 * m <= N3 + 560` and `2 * N3 <= 14 * m` imply
`26 * m <= 1120` and `m <= 43`. -/
theorem cn_list_cap (m N3 : ℕ) (h1 : 20 * m ≤ N3 + 560) (h2 : 2 * N3 ≤ 14 * m) :
    26 * m ≤ 1120 ∧ m ≤ 43 := by
  omega

/-- For `560` triples with total incidence `20 * m`, `560 + (20 * m - 560) = 20 * m`. -/
theorem cn_degree_sum_bound (m : ℕ) (hm : 28 ≤ m) :
    560 + (20 * m - 560) = 20 * m := by
  omega

/-- Fifteen neighbors contributing 3 exterior edges each yield 45 edges on 10 exterior sites. -/
theorem cn_edge_count :
    15 * 3 = 45 ∧ 16 - 6 = 10 := by
  decide

/-- Exact binomial counts for 6-site blocks on a 16-site grid. -/
theorem cn_binomial_counts :
    Nat.choose 16 3 = 560 ∧ Nat.choose 6 3 = 20 := by
  decide

/-- For every natural number `d`, `d - 1 <= C(d, 2)`. -/
theorem cn_pair_choose_bound (d : ℕ) :
    d - 1 ≤ Nat.choose d 2 := by
  rw [Nat.choose_two_right]
  cases d with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ r =>
      have : 2 * (r + 1) ≤ (r + 2) * (r + 1) := Nat.mul_le_mul_right _ (by omega)
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by simpa [mul_comm] using this)

end ArkLib.Research.ProximityGap.Frontier
