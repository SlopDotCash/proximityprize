/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graded Isolation

Exact half-rate graded-isolation parameters, primary cutoff identity, and
support-growth checks from `docs/research/proximity-gap/graded-isolation.md`.

Main results:
- `gi_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 723449485`, `gamma = A - D + 4 = 186578578`, safe error count
  `n - A = 350292339`, and first-failure lower bound `350292340`.
- `gi_primary_cutoff`: exact verification of
  `L_4 = m_4 * A - (ell - 1) * (A - D) = 1679293628534` and `D * v_4 < L_4`
  for `(m_4, v_4, ell) = (2330, 3100, 35)`.
- `gi_primary_margin_pos`: reported primary margin `190263522670034158266` is
  strictly positive.
- `gi_support_growth`: strict growth of `(m, W, v, c, C)` across Light,
  Middle, Linear, and Isolated rows.
- `gi_initial_caps`: initial squarefree product caps `(88, 48)` satisfy
  `48 <= 3 * 88` and lie strictly below Primary caps `(3100, 1714)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate graded-isolation constants and gain `22339`. -/
theorem gi_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723449485
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 186578578 ∧
      n - A = 350292339 ∧ n - A + 1 = 350292340 ∧ (0 : ℕ) < 22339 := by
  norm_num

/-- Exact primary cutoff `L_4 = 1679293628534` exceeds `D * v_4`. -/
theorem gi_primary_cutoff :
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 723449485
    let m4 : ℕ := 2330
    let v4 : ℕ := 3100
    let ell : ℕ := 35
    let L4 : ℕ := m4 * A - (ell - 1) * (A - D)
    L4 = 1679293628534 ∧ D * v4 < L4 := by
  norm_num

/-- Primary margin is strictly positive. -/
theorem gi_primary_margin_pos :
    (0 : ℕ) < 190263522670034158266 := by
  norm_num

/-- Strict monotonicity across Light, Middle, Linear, and Isolated rows. -/
theorem gi_support_growth :
    (1000 < 6000 ∧ 6000 < 32000 ∧ 32000 < 120000) ∧
    (724 < 4344 ∧ 4344 < 23168 ∧ 23168 < 86880) ∧
    (1348 < 8088 ∧ 8088 < 43136 ∧ 43136 < 161760) ∧
    (100 < 570 ∧ 570 < 4272 ∧ 4272 < 16020) ∧
    (4721 < 28326 ∧ 28326 < 151072 ∧ 151072 < 566520) := by
  decide

/-- Initial product caps `(88, 48)` satisfy `48 <= 3 * 88` and lie below Primary caps. -/
theorem gi_initial_caps :
    48 ≤ 3 * 88 ∧ 88 < 3100 ∧ 48 < 1714 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
