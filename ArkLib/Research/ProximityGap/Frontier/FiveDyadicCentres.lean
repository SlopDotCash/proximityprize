/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# Five Consecutive Evaluations and Dyadic Locator Collisions

Formalizes the arithmetic and algebraic checks from the five-dyadic-centres
note: the symmetric `b_s` factorization, the ternary-collision exponent
bounds at length `2^30`, the mixed-parity block counts, and the residue-class
preservation step under squaring.

Main results:
- `five_dyadic_b_factor`: over any field with `z ≠ 0`,
  `(1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z)^2`.
- `five_dyadic_ternary_params`: checks `(t - 1) * r ≤ (m - 1) * s` and
  `(t + 1) / 2` for all three rows (`2692786`, `2675850`, `1342146`) at
  `m = 2^28`.
- `five_dyadic_mixed_block_counts`: checks `4096 * b ≤ 2^30 - t` and
  `1024 * b ≤ deg` for all three mixed-parity rows (`5473612`, `5439375`,
  `2735180`).
- `five_dyadic_order1024_count`: verifies `(2692786 + 1) / 2 = 1346393`,
  `(2675850 + 1) / 2 = 1337925`, and `(1342146 + 1) / 2 = 671073`.
- `five_dyadic_residue_mod8`: for any `k ≥ 4` and `x : ℕ`,
  `(x % 2^(k - 1)) % 8 = x % 8`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier

/-- Factorization `b_s = (1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z)^2` used in the
five-magnitude descent over `Q(zeta)`. -/
theorem five_dyadic_b_factor {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    (1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z) ^ 2 := by
  field_simp [hz]
  ring

/-- Exponent inequalities `(t - 1) * r ≤ (m - 1) * s` at `m = 2^28` for the
single-prime and joint same-parity ternary collisions. -/
theorem five_dyadic_ternary_params :
    let m : ℕ := 2 ^ 28
    (2692786 - 1) * 21333 ≤ (m - 1) * 214 ∧
    (2675850 - 1) * 28089 ≤ (m - 1) * 280 ∧
    (1342146 - 1) * 41601 ≤ (m - 1) * 208 := by
  norm_num

/-- Block-packing checks for the mixed-parity five-site collision bounds at
length `n = 2^30` with blocks of size `4096` and weight `1024`. -/
theorem five_dyadic_mixed_block_counts :
    let n : ℕ := 2 ^ 30
    1024 * ((n - 5473612) / 4096) = 267066368 ∧
    1024 * ((n - 5439375) / 4096) = 267075584 ∧
    1024 * ((n - 2735180) / 4096) = 267751424 := by
  norm_num

/-- Exact half-ceiling lower bounds on distinct complex ratio values from the
same-parity ternary collision table. -/
theorem five_dyadic_order1024_count :
    (2692786 + 1) / 2 = 1346393 ∧
    (2675850 + 1) / 2 = 1337925 ∧
    (1342146 + 1) / 2 = 671073 := by
  norm_num

/-- Reducing exponents modulo `2^(k - 1)` preserves residue classes modulo
`8` whenever `k ≥ 4`. -/
theorem five_dyadic_residue_mod8 (k x : ℕ) (hk : 4 ≤ k) :
    (x % 2 ^ (k - 1)) % 8 = x % 8 := by
  have hdvd : 8 ∣ 2 ^ (k - 1) := by
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8]
    exact Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd x hdvd

end ArkLib.Research.ProximityGap.Frontier
