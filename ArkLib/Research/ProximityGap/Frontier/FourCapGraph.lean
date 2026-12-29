/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Four Cap Graph

Exact four-cap filtration vectors, operator-increment identities, and the
quadratic Taylor graph upper bound from
`docs/research/proximity-gap/four-cap-graph.md`.

Main results:
- `fcg_cap_relation`: `t + 3 * x <= 35` follows from `t <= 23` (for `x <= 4`)
  and from `t + 4 * x <= 40` (for `x >= 5`).
- `fcg_table_identities`: exact filtration-vector identities `B + R = S + E`
  and `B + Z = 2 * E` across all four columns `(total, t+3x, t+4x, weight)`.
- `fcg_operator_increments`: raising operator `P` adds `(0, 3, 4, 1)` and
  partial `d_z` subtracts `(1, 4, 5, 4)`, matching `H -> S`, `H -> R`, `S -> U`,
  `R -> Z`, and `S -> B`.
- `fcg_graph_bound_rational`: exact cross-multiplied verification that the
  reported fraction is strictly below `29348 * k^4` for `k = 2^28`.
- `fcg_bound_below_p254`: `29348 * (2^28)^4 < 2^254`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Integrality yields `t + 3 * x <= 35` from `t <= 23` and `t + 4 * x <= 40`. -/
theorem fcg_cap_relation (t x : ℕ) (ht : t ≤ 23) (h4 : t + 4 * x ≤ 40) :
    t + 3 * x ≤ 35 := by
  omega

/-- Exact filtration-vector identities `B + R = S + E` and `B + Z = 2 * E`. -/
theorem fcg_table_identities :
    (21 + 23 = 22 + 22 ∧ 27 + 38 = 31 + 34 ∧ 30 + 44 = 35 + 39 ∧ 3 + 12 = 7 + 8) ∧
    (21 + 23 = 2 * 22 ∧ 27 + 41 = 2 * 34 ∧ 30 + 48 = 2 * 39 ∧ 3 + 13 = 2 * 8) := by
  decide

/-- Operator increment checks: `P` adds `(0, 3, 4, 1)` and `d_z` subtracts `(1, 4, 5, 4)`. -/
theorem fcg_operator_increments :
    (23 - 1 = 22 ∧ 35 - 4 = 31 ∧ 40 - 5 = 35 ∧ 11 - 4 = 7) ∧
    (23 + 0 = 23 ∧ 35 + 3 = 38 ∧ 40 + 4 = 44 ∧ 11 + 1 = 12) ∧
    (22 + 0 = 22 ∧ 31 + 3 = 34 ∧ 35 + 4 = 39 ∧ 7 + 1 = 8) ∧
    (23 + 0 = 23 ∧ 38 + 3 = 41 ∧ 44 + 4 = 48 ∧ 12 + 1 = 13) ∧
    (22 - 1 = 21 ∧ 31 - 4 = 27 ∧ 35 - 5 = 30 ∧ 7 - 4 = 3) := by
  decide

/-- Exact cross-multiplied comparison of the reported rational bound against `29348 * k^4`. -/
theorem fcg_graph_bound_rational :
    (1735712590226863259722256937536339459299515979181 : ℕ) <
      29348 * ((2 ^ 28 : ℕ) ^ 4) * 11390625000 := by
  norm_num

/-- `29348 * k^4 < 2^254` for `k = 2^28`. -/
theorem fcg_bound_below_p254 :
    29348 * ((2 ^ 28 : ℕ) ^ 4) < (2 ^ 254 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
