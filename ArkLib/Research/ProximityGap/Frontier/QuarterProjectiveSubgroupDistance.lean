/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Distance of Three Directions from Projective Copies of the Subgroup

Exact four-case miss-count bounds and Corvaja-Zannier numerical implications
from `quarter-projective-subgroup-distance.md` at `n = 2^30`, `d = n / 4 - 1`,
and `C = 4993531`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.QuarterProjectiveSubgroupDistance

/-- All four equivalence-class cases bound the good double sites so that
`L1 + L2 + L3 >= 4 * d - good >= 534374144`. -/
theorem four_case_good_sites_bound :
    let n := (2 : ℕ) ^ 30
    let d := n / 4 - 1
    let C := 4993531
    6 * C + 1 ≤ 4 * d - 534374144 ∧
      n / 2 + 2 ≤ 4 * d - 534374144 ∧
      d + 5 * C + 1 ≤ 4 * d - 534374144 ∧
      2 * d + C / 2 + 1 ≤ 4 * d - 534374144 := by
  dsimp
  norm_num

/-- Pigeonhole consequence: if `L1 + L2 + L3 >= 534374144`, then at least
one of the three maps misses at least `178124715` evaluation sites. -/
theorem some_map_misses_threshold {L1 L2 L3 : ℕ}
    (hsum : 534374144 ≤ L1 + L2 + L3) :
    178124715 ≤ L1 ∨ 178124715 ≤ L2 ∨ 178124715 ≤ L3 := by
  omega

/-- Numerical implication of `(a + b - 2)^2 <= 108 * n * (b + 1)` at
`n = 2^30` and `a >= 89478485`: forces `b >= 69148`. -/
theorem companion_lower_bound_general {a b : ℕ}
    (ha : 89478485 ≤ a)
    (hcz : (a + b - 2) ^ 2 ≤ 108 * (2 ^ 30) * (b + 1)) :
    69148 ≤ b := by
  by_contra hb
  have hb' : b ≤ 69147 := by omega
  have h1 : (89478483 + b) ^ 2 ≤ (a + b - 2) ^ 2 := by
    apply Nat.pow_le_pow_left
    omega
  have h2 : (89478483 + b) ^ 2 ≤ 108 * (2 ^ 30) * (b + 1) := le_trans h1 hcz
  zify at h2 hb'
  nlinarith [sq_nonneg ((b : ℤ) - 69147)]

/-- Elementary fifth-power test for `N = X`: when `a + b + c = d = 2^28 - 1`
and `a + b <= 5 * b + |5 * a - n|`, `a + c <= 5 * c + |5 * a - n|`,
we get `a <= 201326591`. -/
theorem unshifted_power_degree_ceiling {a b c : ℕ}
    (hsum : a + b + c = 2 ^ 28 - 1)
    (hb : a + b ≤ 5 * b + Int.natAbs (5 * (a : ℤ) - (2 : ℤ) ^ 30))
    (hc : a + c ≤ 5 * c + Int.natAbs (5 * (a : ℤ) - (2 : ℤ) ^ 30)) :
    a ≤ 201326591 := by
  omega

/-- For `a = 89478485`, `3 * a <= d = 2^28 - 1` (confirming `a >= d / 3`
when `a` is the largest of three degrees summing to `d`). -/
theorem largest_degree_third_check {a b c : ℕ}
    (hsum : a + b + c = 2 ^ 28 - 1) (hab : b ≤ a) (hac : c ≤ a) :
    89478485 ≤ a := by
  omega

end ArkLib.Research.ProximityGap.Frontier.QuarterProjectiveSubgroupDistance
