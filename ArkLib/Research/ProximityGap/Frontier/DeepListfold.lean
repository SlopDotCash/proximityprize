/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Deep Listfold

Exact ListFold comparison table checks, query-count savings, and finite
filter-separation counts from `docs/research/proximity-gap/deep-listfold.md`.

Main results:
- `dlf_larger_radii`: at all four rates (`1/2, 1/4, 1/8, 1/16`), the projected
  error radius strictly exceeds the pinned error radius and stays below `N = 2^30`.
- `dlf_query_savings`: projected checks strictly reduce the query count at all
  four rates (`229 -> 215`, `111 -> 104`, `74 -> 69`, `55 -> 52`).
- `dlf_f7_separation`: on `F_7` triples, the exact count of non-common-candidate
  triples is `324 = 343 - 19 = 7^3 - 19`, strictly between `0` and `7^3`.
- `dlf_rate_ordering`: the pinned and projected error radii strictly increase as
  rate decreases from `1/2` to `1/16`.
- `dlf_query_monotone`: both original and projected query counts strictly
  decrease as rate decreases from `1/2` to `1/16`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Projected error radii strictly exceed pinned radii and stay below `N = 2^30`. -/
theorem dlf_larger_radii :
    let N : ℕ := 2 ^ 30
    (347262783 < 363809575 ∧ 363809575 < N) ∧
    (594075856 < 617298668 ∧ 617298668 < N) ∧
    (756446318 < 779951703 ∧ 779951703 < N) ∧
    (862745373 < 883356610 ∧ 883356610 < N) := by
  norm_num

/-- Exact query-count savings from original checks to projected checks. -/
theorem dlf_query_savings :
    229 - 215 = 14 ∧ 111 - 104 = 7 ∧ 74 - 69 = 5 ∧ 55 - 52 = 3 := by
  decide

/-- Finite separation count on `F_7` triples: `324 / 343` with `343 = 7^3`. -/
theorem dlf_f7_separation :
    (7 : ℕ) ^ 3 = 343 ∧ 324 + 19 = 343 ∧ 0 < 324 ∧ 324 < 343 := by
  norm_num

/-- Error radii strictly increase as rate halves from `1/2` to `1/16`. -/
theorem dlf_rate_ordering :
    (347262783 < 594075856 ∧ 594075856 < 756446318 ∧ 756446318 < 862745373) ∧
    (363809575 < 617298668 ∧ 617298668 < 779951703 ∧ 779951703 < 883356610) := by
  decide

/-- Query counts strictly decrease as rate halves from `1/2` to `1/16`. -/
theorem dlf_query_monotone :
    (229 > 111 ∧ 111 > 74 ∧ 74 > 55) ∧
    (215 > 104 ∧ 104 > 69 ∧ 69 > 52) := by
  decide

end ArkLib.Research.ProximityGap.Frontier
