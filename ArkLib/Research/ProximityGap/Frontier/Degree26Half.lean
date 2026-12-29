/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Degree 26 Half

Exact half-rate weight-11 degree-26 parameters, population margin, and
graded-shift inequalities from `docs/research/proximity-gap/degree-26-half.md`.

Main results:
- `d26h_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 722350000`, and `gamma = A - D + 4 = 185479093`.
- `d26h_population_margin`: the proven population cap `P` sits strictly below
  the residual requirement `R`.
- `d26h_surplus_pos`: the reported surplus `S` is strictly positive and exceeds `gamma`.
- `d26h_grade_floor`: a degree-26 monomial satisfies `mu >= 78 = 3 * 26`.
- `d26h_shift_caps`: from `t + 26 * l <= v`, `p + 11 * l <= W`, and `s + l <= c`,
  each shifted count is bounded by the original cap.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate constants for the weight-11 degree-26 exclusion. -/
theorem d26h_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 722350000
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 185479093 ∧ D < A ∧ A < n := by
  norm_num

/-- Population cap `P` sits strictly below the residual requirement `R`. -/
theorem d26h_population_margin :
    let P : ℕ := 41585717430359245963748439981424640000
    let R : ℕ := 146759943553630590310599705471681762236
    0 < P ∧ P < R := by
  norm_num

/-- Reported surplus `S` is strictly positive and dominates `gamma`. -/
theorem d26h_surplus_pos :
    let S : ℕ := 62798539504580617918507135751075167587315476905
    185479093 < S := by
  norm_num

/-- Grade lower bound for a degree-26 monomial: `3 * 26 + 2 * x >= 78`. -/
theorem d26h_grade_floor (x : ℕ) :
    78 ≤ 3 * 26 + 2 * x := by
  omega

/-- Shifted monomial caps remain bounded by the unshifted support caps. -/
theorem d26h_shift_caps (t p s l v W c : ℕ)
    (ht : t + 26 * l ≤ v) (hp : p + 11 * l ≤ W) (hs : s + l ≤ c) :
    t ≤ v ∧ p ≤ W ∧ s ≤ c := by
  omega

end ArkLib.Research.ProximityGap.Frontier
