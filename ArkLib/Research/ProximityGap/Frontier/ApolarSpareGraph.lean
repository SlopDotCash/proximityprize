/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Apolar Spare Graph

Exact parameter, defect-degree, and intersection-count identities from the
half-rate predecessor spare-graph theorem
(`docs/research/proximity-gap/apolar-spare-graph.md`).

Main results:
- `asg_params`: exact half-rate predecessor constants `n = 2^30`, `k = n / 2`,
  `l = 89478485`, `e = 3 * l = 268435455`, and `n / 4 - 1 = e`.
- `asg_defect_degree_bounds`: for `t = N - (3 * e + 9)` with `3 * e + 9 <= N <= 3 * e + 15`,
  we have `0 <= t <= 6`, and `t = 0 ↔ N = 3 * e + 9`.
- `asg_intersection_count`: the reduced intersection count `l * (t + 3)` satisfies
  `l * (0 + 3) = 3 * l` at `t = 0` and `l * (t + 3) <= 9 * l` for `t <= 6`.
- `asg_bidegree_balance`: for `n = 4 * e + 4` and `e >= 5`, the exact degree
  balance of `W^3 * K = S * R` is `n - 3 * (e + 3) = e - 5`.
- `asg_maximal_defect`: if `1 <= t <= 6`, then `4 * l <= l * (t + 3) <= 9 * l`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact predecessor parameters at `n = 2^30`, `k = n/2`, `e = n/4 - 1 = 3 * l`. -/
theorem asg_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := n / 2
    let l : ℕ := 89478485
    let e : ℕ := 3 * l
    n = 1073741824 ∧ k = 536870912 ∧ e = 268435455 ∧ e = n / 4 - 1 ∧ n = 4 * e + 4 := by
  norm_num

/-- Defect degree `t = N - (3 * e + 9)` lies in `[0, 6]` and vanishes iff `N = 3 * e + 9`. -/
theorem asg_defect_degree_bounds (e N : ℕ) (h1 : 3 * e + 9 ≤ N) (h2 : N ≤ 3 * e + 15) :
    N - (3 * e + 9) ≤ 6 ∧ (N - (3 * e + 9) = 0 ↔ N = 3 * e + 9) := by
  omega

/-- Reduced count `l * (t + 3)` equals `3 * l` at `t = 0` and is at most `9 * l` for `t <= 6`. -/
theorem asg_intersection_count (l t : ℕ) (ht : t ≤ 6) :
    l * (0 + 3) = 3 * l ∧ l * (t + 3) ≤ 9 * l := by
  constructor
  · ring
  · calc l * (t + 3) ≤ l * 9 := Nat.mul_le_mul_left l (by omega)
      _ = 9 * l := by ring

/-- Exact degree balance of `W^3 * K = S * R`: `n - 3*(e+3) = e-5` for `n = 4*e+4`, `e >= 5`. -/
theorem asg_bidegree_balance (e n : ℕ) (hn : n = 4 * e + 4) (he : 5 ≤ e) :
    n - 3 * (e + 3) = e - 5 := by
  omega

/-- For a maximal family at `e + 2` (`1 <= t <= 6`), intersection count lies in `[4 * l, 9 * l]`. -/
theorem asg_maximal_defect (l t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 6) :
    4 * l ≤ l * (t + 3) ∧ l * (t + 3) ≤ 9 * l := by
  constructor
  · calc 4 * l = l * 4 := by ring
      _ ≤ l * (t + 3) := Nat.mul_le_mul_left l (by omega)
  · calc l * (t + 3) ≤ l * 9 := Nat.mul_le_mul_left l (by omega)
      _ = 9 * l := by ring

end ArkLib.Research.ProximityGap.Frontier
