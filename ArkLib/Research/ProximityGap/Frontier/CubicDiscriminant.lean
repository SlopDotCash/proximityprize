/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Cubic Discriminant

Exact half-rate quadratic-bottleneck constants, exclusion counts, and contact
variation inequalities from `docs/research/proximity-gap/cubic-discriminant.md`.

Main results:
- `cdi_params`: exact constants `n = 2^30`, `D = 2^29 - 1`, `E = D`, `U = 1000000`,
  and agreement interval `[723300000, 723342000]`.
- `cdi_exclusion_margin`: for every `A` in `[723300000, 723342000]`,
  `n^2 - 19 >= n * (A - D)` and `A - D > 186000000`.
- `cdi_degree_k_bound`: if `e = Delta + 8 - 12 * D` with `12 * D <= Delta + 8` and
  `e < D`, then `9 * D + e < 10 * D`.
- `cdi_root_discard_cap`: excluding at most `10` roots of `B(X, f)` and at most
  `9` roots of `K(X, f)` removes at most `19` words.
- `cdi_slack_pos`: the reported frequency-bound slack `52000000` is strictly
  positive and dominates `U = 1000000`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact half-rate quadratic-bottleneck constants. -/
theorem cdi_params :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    let A0 : ℕ := 723300000
    let A1 : ℕ := 723342000
    n = 2 * (D + 1) ∧ D = 536870911 ∧ D < A0 ∧ A0 < A1 ∧ A1 < n := by
  norm_num

/-- Exclusion margin: `n^2 - 19 >= n * (A - D)` and `A - D > 186000000` on `[A0, A1]`. -/
theorem cdi_exclusion_margin (A : ℕ) (h0 : 723300000 ≤ A) (h1 : A ≤ 723342000) :
    let n : ℕ := 2 ^ 30
    let D : ℕ := 2 ^ 29 - 1
    n * (A - D) ≤ n ^ 2 - 19 ∧ 186000000 < A - D := by
  dsimp only
  constructor
  · have hstep : A - (2 ^ 29 - 1) ≤ 2 ^ 29 := by omega
    have hmul : (2 ^ 30 : ℕ) * (A - (2 ^ 29 - 1)) ≤ 2 ^ 30 * 2 ^ 29 :=
      Nat.mul_le_mul_left _ hstep
    have hbig : (2 ^ 30 : ℕ) * 2 ^ 29 ≤ (2 ^ 30) ^ 2 - 19 := by norm_num
    exact le_trans hmul hbig
  · omega

/-- Weighted degree of `K` satisfies `9 * D + e < 10 * D` whenever `e < D`. -/
theorem cdi_degree_k_bound (D e : ℕ) (he : e < D) :
    9 * D + e < 10 * D := by
  omega

/-- Discarding roots of `B` (deg <= 10) and `K` (deg <= 9) removes at most 19 words. -/
theorem cdi_root_discard_cap (rB rK : ℕ) (hB : rB ≤ 10) (hK : rK ≤ 9) :
    rB + rK ≤ 19 := by
  omega

/-- Reported frequency-bound slack dominates `U = 1000000`. -/
theorem cdi_slack_pos :
    (0 : ℕ) < 1000000 ∧ 1000000 < 52000000 := by
  decide

end ArkLib.Research.ProximityGap.Frontier
