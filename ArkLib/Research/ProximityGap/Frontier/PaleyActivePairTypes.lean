/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/

import Mathlib.Tactic

set_option autoImplicit false

/-!
# Active Irreducible Pair Types in a Biased Paley Rectangle

Core algebraic, trace-splitting, and Cauchy-Schwarz counting inequalities
from `paley-active-pair-types.md`.
-/

namespace ArkLib.Research.ProximityGap.Frontier.PaleyActivePairTypes

/-- When `T >= delta^4` and `delta^4 >= 2 * (1/m + 1/n)` with `m, n > 0`,
we have `m^2 * n^2 * T - m * n * (m + n - 1) >= delta^4 * m^2 * n^2 / 2`. -/
theorem trace_lower_bound {m n T delta : ℝ}
    (hm : 0 < m) (hn : 0 < n)
    (hT : delta ^ 4 ≤ T)
    (hdel : 2 * (1 / m + 1 / n) ≤ delta ^ 4) :
    delta ^ 4 * m ^ 2 * n ^ 2 / 2 ≤ m ^ 2 * n ^ 2 * T - m * n * (m + n - 1) := by
  have hmn2 : 0 < m ^ 2 * n ^ 2 := by positivity
  have h1 : 2 * m * n * (m + n) ≤ delta ^ 4 * m ^ 2 * n ^ 2 := by
    have heq : 2 * (1 / m + 1 / n) * (m ^ 2 * n ^ 2) = 2 * m * n * (m + n) := by
      field_simp
      ring
    nlinarith [mul_le_mul_of_nonneg_right hdel (le_of_lt hmn2)]
  have h2 : delta ^ 4 * m ^ 2 * n ^ 2 ≤ m ^ 2 * n ^ 2 * T := by
    nlinarith [mul_le_mul_of_nonneg_left hT (le_of_lt hmn2)]
  have h3 : m * n * (m + n - 1) ≤ m * n * (m + n) := by
    nlinarith [mul_pos hm hn]
  linarith

/-- Order of `PGL_2(F_p)` factorization check: `p * (p - 1) * (p + 1) = p^3 - p`. -/
theorem pgl2_order_identity (p : ℤ) :
    p * (p - 1) * (p + 1) = p ^ 3 - p := by
  ring

/-- Two-step discarding budget: if total sum `S >= 0` loses at most `S / 4`
to small eigenvalues and at most `S / 4` to small contributions, at least
`S / 2` survives in the retained set `J`. -/
theorem retained_sum_at_least_half {S S_ret loss1 loss2 : ℝ}
    (h1 : loss1 ≤ S / 4) (h2 : loss2 ≤ S / 4)
    (hsplit : S ≤ S_ret + loss1 + loss2) :
    S / 2 ≤ S_ret := by
  linarith

/-- Cauchy-Schwarz step yielding the active-type count lower bound:
from `(S / 2)^2 <= |J| * C2` and `(p - 1) * L * C2 <= p * E4`, we get
`(p - 1) * L * S^2 <= 4 * |J| * p * E4`. -/
theorem active_type_count_bound {S J C2 p L E4 : ℝ}
    (hp : 1 ≤ p) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hcs : (S / 2) ^ 2 ≤ J * C2)
    (hen : (p - 1) * L * C2 ≤ p * E4) :
    (p - 1) * L * S ^ 2 ≤ 4 * J * p * E4 := by
  have hcoef : 0 ≤ (p - 1) * L := mul_nonneg (by linarith) hL
  have h1 : (p - 1) * L * S ^ 2 ≤ 4 * J * ((p - 1) * L * C2) := by
    nlinarith [mul_le_mul_of_nonneg_left hcs hcoef]
  have h2 : 4 * J * ((p - 1) * L * C2) ≤ 4 * J * (p * E4) :=
    mul_le_mul_of_nonneg_left hen (by linarith)
  linarith

/-- Number of irreducible summands in the unordered-pair representation:
`2 * ((p + 3) / 2) = p + 3` for odd `p`. -/
theorem pair_rep_irreducibles_count {p : ℕ} (hp : p % 2 = 1) :
    2 * ((p + 3) / 2) = p + 3 := by
  omega

end ArkLib.Research.ProximityGap.Frontier.PaleyActivePairTypes
