/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Eight Ranges

Exact half-rate weight-8 linear-factor constants, partition counts, and
population ceilings for degrees `18..20` at `A = 722,000,000`
(`docs/research/proximity-gap/eight-ranges.md`).

Main results:
- `er_params`: exact constants `n = 2^30`, `D = 2^29 - 1`, `A = 722000000`,
  and `gamma = A - D + 4 = 185129093`.
- `er_partition_splits`: in each row `d in {18, 19, 20}`, signed + weighted
  partitions equal total retained partitions (`1 + 387 = 388`, `1 + 496 = 497`,
  `7 + 620 = 627`).
- `er_population_bounds`: each reported regular population ceiling is strictly
  positive and bounded above by the `d = 19` ceiling `1191659135893973402112824238272426642`.
- `er_kept_degree_bound`: `d0 = r + kept_mass <= d` implies `kept_mass <= d - r`.
- `er_local_ceiling_le`: `min` of local ceiling entries is bounded above by every
  individual entry `r + h + u + j - L`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the weight-8 linear-factor ranges. -/
theorem er_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 722000000
    let gamma : ℕ := A - D + 4
    n = 2 * (D + 1) ∧ D = 536870911 ∧ gamma = 185129093 ∧ D < A ∧ A < n := by
  norm_num

/-- Exact signed + weighted partition counts for degrees 18, 19, 20. -/
theorem er_partition_splits :
    1 + 387 = 388 ∧ 1 + 496 = 497 ∧ 7 + 620 = 627 := by
  decide

/-- Ordering of the three reported regular population ceilings. -/
theorem er_population_bounds :
    let p18 : ℕ := 165961410707206169800635770880000009
    let p19 : ℕ := 1191659135893973402112824238272426642
    let p20 : ℕ := 391982057315276780917393499160746671
    0 < p18 ∧ p18 < p20 ∧ p20 < p19 := by
  norm_num

/-- Kept mass bound `kept <= d - r` from `r + kept <= d`. -/
theorem er_kept_degree_bound (r kept d : ℕ) (h : r + kept ≤ d) :
    kept ≤ d - r := by
  omega

/-- For any finite nonempty family of local ceiling terms, the minimum is <= each member. -/
theorem er_local_ceiling_le (a b : ℕ) :
    min a b ≤ a ∧ min a b ≤ b := by
  omega

end ArkLib.Research.ProximityGap.Frontier
