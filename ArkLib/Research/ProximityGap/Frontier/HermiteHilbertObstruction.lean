/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Hermite Hilbert Obstruction

Exact flag-inequality summation-by-parts identities from
`docs/research/proximity-gap/hermite-hilbert-obstruction.md`.

Main results:
- `hho_flag_identity`: exact rearrangement turning
  `m * A * (Z - b_J) <= C_0 + gamma * (J * (Z - b_J) - sum_{j<J} (Z - b_j))`
  into `S <= (m * A - J * gamma) * b_J + gamma * sum_{j<J} b_j` over `ℤ`.
- `hho_length_sum`: exact telescoping identity for `H_J = sum_{j=0}^{J-1} (j+1)*(r_{j+1}-r_j)`
  yielding `H_J + sum_{j=0}^{J-1} r_j = J * r_J` (with `r_0 = 0`).
- `hho_nullity_antitone`: for a decreasing flag `b_{j+1} <= b_j <= Z`, the
  complementary rank `r_j = Z - b_j` is monotone nondecreasing.
- `hho_full_rank_bound`: when `b_J = 0`, the bound (1) reduces directly to
  `S <= gamma * sum_{j<J} b_j`.
- `hho_params`: exact half-rate constants `n = 2^30`, `k = 2^29`, `D = k - 1`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact integer rearrangement of the Hermite flag inequality (1). -/
theorem hho_flag_identity (mA Z C0 gamma J bJ sumR sumB : ℤ)
    (hsum : sumR + sumB = J * Z)
    (hineq : mA * (Z - bJ) ≤ C0 + gamma * (J * (Z - bJ) - sumR)) :
    mA * Z - C0 ≤ (mA - J * gamma) * bJ + gamma * sumB := by
  have h1 : gamma * (sumR + sumB) = gamma * (J * Z) := congrArg (gamma * ·) hsum
  linarith

/-- Telescoping identity for the derivative-length sum `H_J + sum_{j<J} r_j = J * r_J`. -/
theorem hho_length_sum (J : ℕ) (r : ℕ → ℕ)
    (hmono : ∀ j, j < J → r j ≤ r (j + 1)) :
    (∑ j ∈ Finset.range J, (j + 1) * (r (j + 1) - r j)) +
      ∑ j ∈ Finset.range J, r j = J * r J := by
  induction J with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hprev := ih (fun j hj => hmono j (Nat.lt_succ_of_lt hj))
    have hle : r k ≤ r (k + 1) := hmono k (Nat.lt_succ_self k)
    zify [hle] at hprev ⊢
    linarith

/-- Complementary ranks `r_j = Z - b_j` are monotone when nullities `b_j` are antitone. -/
theorem hho_nullity_antitone (Z b1 b2 : ℕ) (h : b2 ≤ b1) :
    Z - b1 ≤ Z - b2 :=
  Nat.sub_le_sub_left h Z

/-- Full-rank specialization (`b_J = 0`) recovers (2): `S <= gamma * H`. -/
theorem hho_full_rank_bound (mA J gamma S H : ℤ) (h : S ≤ (mA - J * gamma) * 0 + gamma * H) :
    S ≤ gamma * H := by
  linarith

/-- Exact half-rate constants used in the quadratic obstruction example. -/
theorem hho_params :
    (2 : ℕ) ^ 30 = 2 * 2 ^ 29 ∧ (2 ^ 29 : ℕ) - 1 = 536870911 := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
