/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Half-Rate MCA Threshold on a Smooth Octagon

Formalizes the exact prime factorizations of all ten determinant norms over
`Z[zeta_8]`, showing that their odd prime divisors are precisely `{3, 17, 31}`,
together with the `3 + 3 + 2` partition label count, the `56`-plane cap, the
budget-six checks, and the Proth square-root inequality for `387 * 2^122 + 1`.

Main results:
- `octagon_ten_norm_factorizations`: exact prime factorizations of all ten
  norms from the smooth-octagon table (`256, 1024, 18496, 246016, 16384,
  20736, 65536, 73984, 4096, 331776`), isolating odd primes `{3, 17, 31}`.
- `octagon_partition_and_triple_counts`: `C(3,2) + C(3,2) + C(2,2) = 7`,
  `1 + 7 / 2 = 4`, and `C(8, 3) = 56`.
- `octagon_budget_six_checks`: `17^32 / 2^128 = 6` and
  `(387 * 2^122 + 1) / 2^128 = 6`.
- `octagon_proth_ineq`: `387 * 2^122 + 1 < (2^122)^2`.
- `octagon_norm_nonneg`: `(a^2 - c^2 + 2*b*d)^2 + (2*a*c - b^2 + d^2)^2 ≥ 0`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact prime factorizations of all ten absolute norms arising from the
`140` ordered triple partitions of the smooth octagon over `Z[zeta_8]`. -/
theorem octagon_ten_norm_factorizations :
    256 = 2 ^ 8 ∧
    1024 = 2 ^ 10 ∧
    18496 = 2 ^ 6 * 17 ^ 2 ∧
    246016 = 2 ^ 8 * 31 ^ 2 ∧
    16384 = 2 ^ 14 ∧
    20736 = 2 ^ 8 * 3 ^ 4 ∧
    65536 = 2 ^ 16 ∧
    73984 = 2 ^ 8 * 17 ^ 2 ∧
    4096 = 2 ^ 12 ∧
    331776 = 2 ^ 12 * 3 ^ 4 := by
  norm_num

/-- Label counts for the `3 + 3 + 2` partition (`7`), the single-vertex
pencil bound (`1 + floor(7/2) = 4`), and three-error planes (`C(8, 3) = 56`). -/
theorem octagon_partition_and_triple_counts :
    Nat.choose 3 2 + Nat.choose 3 2 + Nat.choose 2 2 = 7 ∧
    1 + 7 / 2 = 4 ∧
    Nat.choose 8 3 = 56 := by
  have hc3 : Nat.choose 3 2 = 3 := by decide
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc8 : Nat.choose 8 3 = 56 := by decide
  rw [hc3, hc2, hc8]
  norm_num

/-- Both comparison fields `GF(17^32)` and `GF(387 * 2^122 + 1)` have exact
128-bit budget `6`. -/
theorem octagon_budget_six_checks :
    17 ^ 32 / 2 ^ 128 = 6 ∧
    (387 * 2 ^ 122 + 1) / 2 ^ 128 = 6 := by
  norm_num

/-- Proth square-root inequality for `q = 387 * 2^122 + 1`. -/
theorem octagon_proth_ineq :
    387 * 2 ^ 122 + 1 < (2 ^ 122) ^ 2 := by
  norm_num

/-- Nonnegativity of the `Q(zeta_8) / Q` norm formula on integer
coordinates. -/
theorem octagon_norm_nonneg (a b c d : ℤ) :
    0 ≤ (a ^ 2 - c ^ 2 + 2 * b * d) ^ 2 + (2 * a * c - b ^ 2 + d ^ 2) ^ 2 := by
  positivity

end ArkLib.Research.ProximityGap.Frontier
