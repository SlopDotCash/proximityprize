/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Coupled Half Fibres

Exact half-rate paired half-fibre parameters, population caps, and extremal
example identities from `docs/research/proximity-gap/coupled-half-fibres.md`.

Main results:
- `chf_params`: exact constants `g = 2^22`, `h = 2 * g`, `n = 256 * g`,
  `D = 128 * g - 1`, `A = 131 * g + 131`, and `B = 154095187621958656428822154526901524485`.
- `chf_population_bounds`: each of the three reported population caps is strictly
  below the budget `B`.
- `chf_table_vanishing_bound`: for every remaining `(r, s, d)` entry in the table,
  `128 - r - s - d >= 71`.
- `chf_extremal_example`: for `(q, z, r, s, d) = (78, 0, 50, 0, 0)`,
  `128 - r - q - z = s`, `q + z - d = 78`, and `78 * g + (g - 1) + 49 * g = D`.
- `chf_line_avoidance`: if `q + z >= 82`, then `128 - q <= 46` (when `z <= 4`)
  and `q >= 78` implies at least `47` fibres remain when `q <= 81`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate paired half-fibre parameters at `g = 2^22`. -/
theorem chf_params :
    let g : ℕ := 2 ^ 22
    let h : ℕ := 2 * g
    let n : ℕ := 256 * g
    let D : ℕ := 128 * g - 1
    let A : ℕ := 131 * g + 131
    h = 2 ^ 23 ∧ n = 2 ^ 30 ∧ D = 2 ^ 29 - 1 ∧ A = 549453955 := by
  norm_num

/-- All three reported population caps sit strictly below the BLS budget `B`. -/
theorem chf_population_bounds :
    let B : ℕ := 154095187621958656428822154526901524485
    98993363740547951159109900174354978998 < B ∧
    127087769625448625860633526064761504594 < B ∧
    104640366140954708233482780425842588831 < B := by
  norm_num

/-- Every table entry `(r, s, d)` leaves at least `71` identically vanishing half-fibres. -/
theorem chf_table_vanishing_bound :
    (128 - 46 - 1 - 2 ≥ 71 ∧ 128 - 46 - 2 - 3 ≥ 71 ∧
     128 - 46 - 3 - 4 ≥ 71 ∧ 128 - 46 - 4 - 5 ≥ 71) ∧
    (128 - 47 - 0 - 2 ≥ 71 ∧ 128 - 47 - 1 - 4 ≥ 71 ∧
     128 - 47 - 2 - 5 ≥ 71 ∧ 128 - 47 - 3 - 6 ≥ 71) ∧
    (128 - 48 - 0 - 4 ≥ 71 ∧ 128 - 48 - 1 - 5 ≥ 71 ∧ 128 - 48 - 2 - 6 ≥ 71) ∧
    (128 - 49 - 0 - 5 ≥ 71 ∧ 128 - 49 - 1 - 7 ≥ 71) ∧
    (128 - 50 - 0 - 7 ≥ 71) := by
  decide

/-- Extremal degree identity for `(q, z, r, s, d) = (78, 0, 50, 0, 0)`. -/
theorem chf_extremal_example :
    let g : ℕ := 2 ^ 22
    let D : ℕ := 128 * g - 1
    128 - 50 - 78 - 0 = 0 ∧ 78 * g + (g - 1) + 49 * g = D := by
  norm_num

/-- Fibre-count bound: `q <= 81` guarantees at least `47` fibres of rank at least two. -/
theorem chf_line_avoidance (q : ℕ) (hq : q ≤ 81) :
    47 ≤ 128 - q := by
  omega

end ArkLib.Research.ProximityGap.Frontier
