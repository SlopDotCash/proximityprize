/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Clipped Tangent

Exact quarter-rate primary-row parameters, cutoff identities, and support
monotonicity checks from `docs/research/proximity-gap/clipped-tangent.md`.

Main results:
- `ct_params`: exact quarter-rate constants `n = 2^30`, `k = 2^28`, `D = k - 1`,
  `A = 475514980`, `delta = A - D`, `gamma = delta + 4`, `theta = 2 * gamma - 1`,
  and safe error count `n - A = 598226844`.
- `ct_primary_cutoff`: exact primary cutoff
  `L_4 = m_4 * A - (ell - 1) * delta = 1089535184225` and contact margin
  `L_4 - D * v_4 = 224107835` for `(m_4, v_4, ell) = (2310, 4058, 44)`.
- `ct_primary_surplus_pos`: the reported primary rank surplus
  `370980280900913323098` is strictly positive and `L_4 > D * v_4`.
- `ct_support_ladder`: strict growth of `(m, W, v, c, C)` across Primary,
  Early, Late higher, and Isolated quadratic rows.
- `ct_additivity_degree`: additivity of degree bounds under product formation
  `(d1 + d2 <= d0)` implies both individual factors are bounded by `d0`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact quarter-rate parameter identities and safe error count `n - A`. -/
theorem ct_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 28
    let D : ℕ := k - 1
    let A : ℕ := 475514980
    let delta : ℕ := A - D
    let gamma : ℕ := delta + 4
    let theta : ℕ := 2 * gamma - 1
    n = 4 * k ∧ D = 268435455 ∧ delta = 207079525 ∧
      gamma = 207079529 ∧ theta = 414159057 ∧ n - A = 598226844 := by
  norm_num

/-- Exact primary cutoff `L_4` and contact margin `L_4 - D * v_4`. -/
theorem ct_primary_cutoff :
    let D : ℕ := 2 ^ 28 - 1
    let A : ℕ := 475514980
    let delta : ℕ := A - D
    let m4 : ℕ := 2310
    let v4 : ℕ := 4058
    let ell : ℕ := 44
    let L4 : ℕ := m4 * A - (ell - 1) * delta
    L4 = 1089535184225 ∧ L4 - D * v4 = 224107835 := by
  norm_num

/-- Reported primary rank surplus is strictly positive and `D * v4 < L4`. -/
theorem ct_primary_surplus_pos :
    (0 : ℕ) < 370980280900913323098 ∧
    (2 ^ 28 - 1) * 4058 < (1089535184225 : ℕ) := by
  norm_num

/-- Strict monotonicity across Primary, Early, Late higher, and Isolated quadratic rows. -/
theorem ct_support_ladder :
    (2310 < 12500 ∧ 12500 < 29000 ∧ 29000 < 320000) ∧
    (2264 < 12000 ∧ 12000 < 27811 ∧ 27811 < 306880) ∧
    (4058 < 22142 ∧ 22142 < 51371 ∧ 51371 < 566858) ∧
    (416 < 1688 ∧ 1688 < 3552 ∧ 3552 < 39200) ∧
    (11180 < 60500 ∧ 60500 < 140438 ∧ 140438 < 1549664) := by
  decide

/-- Additivity of degree/weight bounds on products implies factorwise upper bounds. -/
theorem ct_additivity_degree (d1 d2 d0 : ℕ) (h : d1 + d2 ≤ d0) :
    d1 ≤ d0 ∧ d2 ≤ d0 := by
  omega

end ArkLib.Research.ProximityGap.Frontier
