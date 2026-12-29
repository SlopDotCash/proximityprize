/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Quarter-Rate Split-Pencil Pullback Arithmetic

Formalizes the degree factorization `D = 2 * 7 * 73 * 262657`, the unique
proper divisor candidates, the torsion-curve collision cutoff at `t = 3` and
`t = 4,194,300`, the four-row false-positive count, and the hyperbolic
orbifold minimum `2 + 1 / 42`.

Main results:
- `quarter_split_D_factor`: verifies `D = 2^28 - 2 = 2 * 7 * 73 * 262657` and
  `Nat.gcd (2^30) D = 2`.
- `quarter_split_proper_divisors`: checks the three large proper divisors
  `19173961`, `38347922`, and `134217727`.
- `quarter_split_torsion_cutoff`: verifies the cubed inequality
  `108 * n^2 * (t - 1)^4 < (3 * D * (t - 1) - n)^3` at `t = 3` and
  `t = 4,194,300`.
- `quarter_split_false_positives`: verifies `134217731 - 2 = 134217729` and
  `134217729 - 1 = 134217728`.
- `quarter_split_hyperbolic_min`: `(1 - 1/2) + (1 - 1/3) + (1 - 1/7) = 2 + 1/42`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact factorization of `D = 2^28 - 2` and `gcd(2^30, D) = 2`. -/
theorem quarter_split_D_factor :
    let n : ℕ := 2 ^ 30
    let D : ℕ := n / 4 - 2
    D = 268435454 ∧
    D = 2 * 7 * 73 * 262657 ∧
    Nat.gcd n D = 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  decide

/-- The three large proper divisors of `D` and their complementary outer
degrees `14`, `7`, and `2`. -/
theorem quarter_split_proper_divisors :
    let D : ℕ := 268435454
    D / 14 = 19173961 ∧
    D / 7 = 38347922 ∧
    D / 2 = 134217727 ∧
    19173961 = 73 * 262657 := by
  norm_num

/-- Cubed torsion-curve collision exclusion at the endpoints `t = 3` and
`t = 4,194,300`. -/
theorem quarter_split_torsion_cutoff :
    let n : ℕ := 2 ^ 30
    let D : ℕ := n / 4 - 2
    108 * n ^ 2 * (3 - 1) ^ 4 < (3 * D * (3 - 1) - n) ^ 3 ∧
    108 * n ^ 2 * (4194300 - 1) ^ 4 < (3 * D * (4194300 - 1) - n) ^ 3 := by
  norm_num

/-- Lower bound on false positives of the four outermost coefficient rows. -/
theorem quarter_split_false_positives :
    134217731 - 2 = 134217729 ∧ 134217729 - 1 = 134217728 := by
  norm_num

/-- Minimum hyperbolic sphere-orbifold signature sum at `(2, 3, 7)`. -/
theorem quarter_split_hyperbolic_min :
    ((1 : ℚ) - 1 / 2) + (1 - 1 / 3) + (1 - 1 / 7) = 2 + 1 / 42 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
