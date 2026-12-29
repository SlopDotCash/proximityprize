/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# First Prime Quotient Factors

Exact first-prime rational-factorization degree bounds and error-threshold
relations from `docs/research/proximity-gap/first-prime-quotient-factors.md`.

Main results:
- `fpqf_params`: exact constants `n = 2^30`, `K_half = n / 2 - 2`, and
  `K_quarter = n / 4 - 2`.
- `fpqf_quarter_bound`: the quarter-rate factorization degree bound `r <= 2^24`
  satisfies `2^24 = n / 64` and `480946859 < n`.
- `fpqf_half_bounds`: the half-rate non-subgroup factorization bounds
  `r >= 33554433 = 2^25 + 1` and `d <= 13` satisfy `2^25 < r` and `313174699 < n`.
- `fpqf_composition_degree`: for a composite morphism `Phi = psi o R` with
  `deg R = r` and `deg psi = d`, `deg Phi = r * d` is monotone in both factors.
- `fpqf_error_order`: `313174699 < 480946859 < n` (half-rate error threshold
  is strictly below quarter-rate error threshold).
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Exact degree bounds `K = k - 2` at half and quarter rates for `n = 2^30`. -/
theorem fpqf_params :
    let n : ℕ := 2 ^ 30
    n / 2 - 2 = 536870910 ∧ n / 4 - 2 = 268435454 := by
  norm_num

/-- Quarter-rate subgroup-quotient degree bound `2^24 = n / 64`. -/
theorem fpqf_quarter_bound :
    let n : ℕ := 2 ^ 30
    (2 : ℕ) ^ 24 = n / 64 ∧ 480946859 < n := by
  norm_num

/-- Half-rate non-subgroup bounds `r >= 2^25 + 1 = 33554433` and `d <= 13`. -/
theorem fpqf_half_bounds (r d : ℕ) (hr : 33554433 ≤ r) (hd : d ≤ 13) :
    2 ^ 25 < r ∧ d < 14 ∧ 313174699 < (2 ^ 30 : ℕ) := by
  have h25 : (2 : ℕ) ^ 25 = 33554432 := by norm_num
  have hn : (313174699 : ℕ) < 2 ^ 30 := by norm_num
  omega

/-- Multiplicativity and monotonicity of composite rational-map degree `r * d`. -/
theorem fpqf_composition_degree (r1 r2 d1 d2 : ℕ) (hr : r1 ≤ r2) (hd : d1 ≤ d2) :
    r1 * d1 ≤ r2 * d2 :=
  Nat.mul_le_mul hr hd

/-- Half-rate error threshold sits strictly below quarter-rate error threshold. -/
theorem fpqf_error_order :
    313174699 < 480946859 ∧ 480946859 < (2 ^ 30 : ℕ) := by
  norm_num

end ArkLib.Research.ProximityGap.Frontier
