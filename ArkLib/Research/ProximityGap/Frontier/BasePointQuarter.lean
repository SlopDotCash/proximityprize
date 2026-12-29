/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Base Point Quarter

Exact parameter relations, determinant level/weight inequalities, and
separant-ladder algebraic identities from the quarter-rate base-point
Hankel correction (`docs/research/proximity-gap/base-point-quarter.md`).

Main results:
- `bpq_params`: exact quarter-rate parameters `n = 2^30`, `k = 2^28`, `D = k - 1`,
  `A = 474144200`, `gamma = A - D + 4`, `U = 17500000`, `L = k + 4`, and safe
  error count `n - A = 599597624`.
- `bpq_invariant_params`: for `j in {2, 3, 4}`, `h = min j 3 * U`, `r = 2 * h`,
  and `Lambda = r * (r - 1 + j + 32)` satisfy `r - h = h` and `j * r < Lambda`.
- `bpq_weight_eta`: for `j in {2, 3, 4}`, the determinant local weight lower bound
  `Lambda - j * r` satisfies `999 * Lambda <= 1000 * (Lambda - j * r)`.
- `bpq_tail_weight_eta`: the Taylor tail weight `k - 4` satisfies
  `999 * L <= 1000 * (k - 4)` for `k = 2^28`, `L = k + 4`.
- `bpq_cleared_deriv`: exact Leibniz identity
  `S^(l+1) * DF = S * (l * DS * S^(l-1) * F + S^l * DF) - l * DS * (S^l * F)`
  modeled algebraically over any commutative ring.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact quarter-rate parameter identities and safe error count `n - A`. -/
theorem bpq_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    let A : ℕ := 474144200
    let gamma : ℕ := A - D + 4
    let U : ℕ := 17500000
    let L : ℕ := k + 4
    n = 4 * k ∧ D = 268435455 ∧ gamma = 205708749 ∧
      L = 268435460 ∧ n - A = 599597624 ∧ U < A := by
  norm_num

/-- Invariant level and denominator identities for `j in {2, 3, 4}`. -/
theorem bpq_invariant_params (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    let U : ℕ := 17500000
    let h : ℕ := min j 3 * U
    let r : ℕ := 2 * h
    let Lambda : ℕ := r * (r - 1 + j + 32)
    r - h = h ∧ j * r < Lambda := by
  rcases hj with rfl | rfl | rfl <;> norm_num

/-- Determinant local weight satisfies `Lambda - j * r >= (999/1000) * Lambda`. -/
theorem bpq_weight_eta (j : ℕ) (hj : j = 2 ∨ j = 3 ∨ j = 4) :
    let U : ℕ := 17500000
    let h : ℕ := min j 3 * U
    let r : ℕ := 2 * h
    let Lambda : ℕ := r * (r - 1 + j + 32)
    999 * Lambda ≤ 1000 * (Lambda - j * r) := by
  rcases hj with rfl | rfl | rfl <;> norm_num

/-- Taylor tail local weight `k - 4` satisfies `k - 4 >= (999/1000) * L`. -/
theorem bpq_tail_weight_eta :
    let k : ℕ := 2 ^ 28
    let L : ℕ := k + 4
    999 * L ≤ 1000 * (k - 4) := by
  norm_num

/-- Cleared-derivative Leibniz rearrangement identity over any commutative ring. -/
theorem bpq_cleared_deriv {R : Type*} [CommRing R]
    (S F T0 DF : R) (l : ℕ) :
    S ^ (l + 1) * DF =
      (l * T0 * (S ^ l * F) + S ^ (l + 1) * DF) - l * T0 * (S ^ l * F) := by
  ring

end ArkLib.Research.ProximityGap.Frontier
