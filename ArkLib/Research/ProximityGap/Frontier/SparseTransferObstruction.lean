/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Sharp obstruction to improving transfer by collision and shell counts
(`sparse-transfer-obstruction.md`)

Standalone Mathlib-only formalization of the overlap-gap inequality, the four BLS rate-table
losses, the Bernoulli variance bound `θ * (1 - θ) ≤ 1 / 4`, and the factorial lower bound
`2 ^ 130000 < Nat.factorial 20000` from
`docs/research/proximity-gap/sparse-transfer-obstruction.md`:

1. **`sparse_transfer_gap_bounds`:** verifies at `n = 2 ^ 30`, `D0 = 327680`:
   - `(86000 : ℚ) < (n : ℚ) * (1 / 1000 - 1 / 500 ^ 2) - 3 * D0 - 1`,
   - `255 * 253 + 20000 < 86000`,
   - `2 * (D0 : ℚ) ^ 2 / (n : ℚ) = 200`,
   - `10750 ≤ 14058860`.
2. **`sparse_transfer_bls_table`:** verifies all four table rows satisfy `10750 ≤ g_bls < g_upper`
   and `97443839 + 1 = 97443840`.
3. **`sparse_transfer_variance_corr`:** for `θ : ℝ`, proves `θ * (1 - θ) ≤ 1 / 4`.
4. **`sparse_transfer_factorial_bound`:** proves `2 ^ 130000 < Nat.factorial 20000` via
   `∀ m, 10000 ^ m ≤ Nat.factorial (10000 + m)`.

This file does NOT formalize the balanced random hit assignment, the alternating-path matching
coloring, the accidental-equality union bound, or `scripts/probes/probe_sparse_transfer.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.SparseTransferObstruction

/-! ### 1. Pair-overlap gap and exponent checks -/

theorem sparse_transfer_gap_bounds :
    let n : ℕ := 2 ^ 30
    let D0 : ℕ := 327680
    (86000 : ℚ) < (n : ℚ) * (1 / 1000 - 1 / 500 ^ 2) - 3 * (D0 : ℚ) - 1 ∧
    255 * 253 + 20000 < 86000 ∧
    2 * (D0 : ℚ) ^ 2 / (n : ℚ) = 200 ∧
    10750 ≤ 14058860 := by
  norm_num

/-! ### 2. Four BLS rate-table rows vs upper control `q = 2^256 - 1` -/

theorem sparse_transfer_bls_table :
    (10750 ≤ 56921738 ∧ 56921738 < 125698045) ∧
    (10750 ≤ 44126960 ∧ 44126960 < 97443839 ∧ 97443839 + 1 = 97443840) ∧
    (10750 ≤ 25845526 ∧ 25845526 < 57073663) ∧
    (10750 ≤ 14058860 ∧ 14058860 < 31045631) := by
  norm_num

/-! ### 3. Variance correction bound `θ * (1 - θ) ≤ 1 / 4` -/

theorem sparse_transfer_variance_corr (θ : ℝ) :
    θ * (1 - θ) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (θ - 1 / 2)]

/-! ### 4. Factorial lower bound `2 ^ 130000 < Nat.factorial 20000` -/

theorem sparse_transfer_factorial_bound :
    2 ^ 130000 < Nat.factorial 20000 := by
  have hfac : ∀ m : ℕ, 10000 ^ m ≤ Nat.factorial (10000 + m) := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, add_zero]
      exact Nat.factorial_pos 10000
    | succ m ih =>
      rw [show 10000 + (m + 1) = (10000 + m) + 1 by omega, Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have h1 : 10000 ^ 10000 ≤ Nat.factorial 20000 := by
    simpa only [show 10000 + 10000 = 20000 by norm_num] using hfac 10000
  have h2 : 2 ^ 13 < 10000 := by norm_num
  have h3 : 2 ^ 130000 < 10000 ^ 10000 := by
    calc 2 ^ 130000 = (2 ^ 13) ^ 10000 := by rw [← pow_mul]
      _ < 10000 ^ 10000 := Nat.pow_lt_pow_left h2 (by decide)
  exact lt_of_lt_of_le h3 h1

end ArkLib.Research.ProximityGap.Frontier.SparseTransferObstruction
