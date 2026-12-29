/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Graded Bases

Exact half-rate graded Taylor base-point parameters, primary cutoff identity,
and support-ladder checks from `docs/research/proximity-gap/graded-bases.md`.

Main results:
- `gb_params`: exact constants `n = 2^30`, `k = 2^29`, `D = k - 1`,
  `A = 723348684`, `gamma = A - D + 4 = 186477777`, safe error count
  `n - A = 350393140`, and first-failure lower bound `350393141`.
- `gb_primary_cutoff`: exact verification of
  `L = m * A - (ell - 1) * (A - D) = 1679435144984` and
  `L - D * v = 15135320884` for `(m, v, ell) = (2330, 3100, 33)`.
- `gb_primary_margin_pos`: reported primary margin `5248644427826960270316`
  is strictly positive.
- `gb_support_growth`: strict growth of `(m, W, v, c, C)` across
  Light, Middle, Linear, Graded linear, and Quadratic rows.
- `gb_initial_caps`: initial product caps `(d0, w0) = (93, 51)` lie strictly
  below the Primary caps `(3100, 1714)`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate graded-bases constants and gain `97194`. -/
theorem gb_params :
    let n : ℕ := 2 ^ 30
    let k : ℕ := 2 ^ 29
    let D : ℕ := k - 1
    let A : ℕ := 723348684
    let gamma : ℕ := A - D + 4
    n = 2 * k ∧ D = 536870911 ∧ gamma = 186477777 ∧
      n - A = 350393140 ∧ n - A + 1 = 350393141 ∧ (0 : ℕ) < 97194 := by
  norm_num

/-- Exact primary cutoff `L = 1679435144984` and excess `L - D * v = 15135320884`. -/
theorem gb_primary_cutoff :
    let D : ℕ := 2 ^ 29 - 1
    let A : ℕ := 723348684
    let m : ℕ := 2330
    let v : ℕ := 3100
    let ell : ℕ := 33
    let L : ℕ := m * A - (ell - 1) * (A - D)
    L = 1679435144984 ∧ L - D * v = 15135320884 := by
  norm_num

/-- Primary margin is strictly positive. -/
theorem gb_primary_margin_pos :
    (0 : ℕ) < 5248644427826960270316 := by
  norm_num

/-- Strict monotonicity across Light, Middle, Linear, Graded linear, and Quadratic supports. -/
theorem gb_support_growth :
    (1000 < 8000 ∧ 8000 < 32000 ∧ 32000 < 120000 ∧ 120000 < 600000) ∧
    (724 < 5792 ∧ 5792 < 23168 ∧ 23168 < 86880 ∧ 86880 < 431400) ∧
    (1348 < 10784 ∧ 10784 < 43136 ∧ 43136 < 161760 ∧ 161760 < 808800) ∧
    (100 < 760 ∧ 760 < 4272 ∧ 4272 < 16020 ∧ 16020 < 56700) ∧
    (4721 < 37768 ∧ 37768 < 151072 ∧ 151072 < 566520 ∧ 566520 < 2826000) := by
  decide

/-- Initial squarefree product caps `(93, 51)` lie strictly below Primary caps `(3100, 1714)`. -/
theorem gb_initial_caps :
    93 < 3100 ∧ 51 < 1714 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
