/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Thresholds on the Sixteen-Point Subgroup of GF(17^32)

Formalizes the exact 128-bit budget `floor(17^32 / 2^128) = 6`, the integer
binomial inequalities closing the half-rate (`≤ 6` at `5` errors) and
quarter-rate (`≤ 5` at `8` errors) list bounds, the pivot count
`C(16, 5) = 4368`, and the cubic-spike MCA hypotheses for `k ∈ {1, 2, 4}`.

Main results:
- `sixteen_prime_budget`: `17 ^ 32 / 2 ^ 128 = 6`.
- `sixteen_prime_half_rate_ineq`: for every `a : ℤ`,
  `8 * a - 20 ≤ a * (a - 1)` (i.e., `4 * a - 10 ≤ C(a, 2)`).
- `sixteen_prime_half_rate_contra`: `7 * C(7, 2) = 147 < 148 = 4 * 77 - 16 * 10`.
- `sixteen_prime_quarter_rate_ineq`: for every `a : ℤ`,
  `4 * a - 6 ≤ a * (a - 1)` (i.e., `2 * a - 3 ≤ C(a, 2)`), and
  `3 * C(6, 2) = 45 < 48`.
- `sixteen_prime_mca_spike`: verifies `k + 2*B ≤ 16`, `3*k + 2*B < 37`,
  `3 ∣ B` for `B = 6`, `k ∈ {1, 2, 4}`, and `C(16, 5) = 4368`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact 128-bit budget `floor(17^32 / 2^128) = 6` on `GF(17^32)`. -/
theorem sixteen_prime_budget :
    17 ^ 32 / 2 ^ 128 = 6 := by
  norm_num

/-- Cleared-denominator integer inequality `4 * a - 10 ≤ a * (a - 1) / 2`
holding for every integer `a`. -/
theorem sixteen_prime_half_rate_ineq (a : ℤ) :
    8 * a - 20 ≤ a * (a - 1) := by
  have hfac : a * (a - 1) - (8 * a - 20) = (a - 4) * (a - 5) := by ring
  by_cases h1 : a ≤ 4
  · nlinarith
  · have h2 : 5 ≤ a := by omega
    nlinarith

/-- Contradiction ruling out `7` words at `5` errors on any injective
`16`-point domain at rate `1/2`. -/
theorem sixteen_prime_half_rate_contra :
    4 * 77 - 16 * 10 = 148 ∧
    7 * Nat.choose 7 2 = 147 ∧
    147 < 148 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  have hc : Nat.choose 7 2 = 21 := by decide
  rw [hc]

/-- Cleared-denominator integer inequality `2 * a - 3 ≤ a * (a - 1) / 2` and
the quarter-rate contradiction `3 * C(6, 2) = 45 < 48`. -/
theorem sixteen_prime_quarter_rate_ineq (a : ℤ) :
    4 * a - 6 ≤ a * (a - 1) ∧
    3 * Nat.choose 6 2 = 45 ∧
    45 < 48 := by
  refine ⟨?_, ?_, by norm_num⟩
  · have hfac : a * (a - 1) - (4 * a - 6) = (a - 2) * (a - 3) := by ring
    by_cases h1 : a ≤ 2
    · nlinarith
    · have h2 : 3 ≤ a := by omega
      nlinarith
  · have hc : Nat.choose 6 2 = 15 := by decide
    rw [hc]

/-- Cubic-spike MCA hypotheses at `B = 6` for dimensions `k = 1, 2, 4` and
exact pivot count `C(16, 5) = 4368`. -/
theorem sixteen_prime_mca_spike :
    let B : ℕ := 6
    (1 + 2 * B ≤ 16 ∧ 3 * 1 + 2 * B < 37) ∧
    (2 + 2 * B ≤ 16 ∧ 3 * 2 + 2 * B < 37) ∧
    (4 + 2 * B ≤ 16 ∧ 3 * 4 + 2 * B < 37) ∧
    3 ∣ B ∧
    Nat.choose 16 5 = 4368 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [Nat.choose_eq_descFactorial_div_factorial]
  norm_num [Nat.descFactorial, Nat.factorial]

end ArkLib.Research.ProximityGap.Frontier
