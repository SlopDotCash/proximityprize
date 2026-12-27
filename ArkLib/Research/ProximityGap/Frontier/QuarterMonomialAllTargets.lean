/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Tactic

/-!
# Arbitrary targets for four-monomial cross ratios (`quarter-monomial-all-targets.md`)

Standalone Mathlib-only formalization of the reduction, fiber-threshold, parity-gcd, and
coset-cap lemmas from `docs/research/proximity-gap/quarter-monomial-all-targets.md`:

1. **`score_reduction_via_gcd`:** for `n, g, m0, r0 : ℕ` with `0 < g`, setting `k = gcd n g`,
   `N = n / k`, `m = g * m0`, `r = k * r0`, proves that
   `16 * (2 * r0 - 3 * m0) ≤ 9 * N` implies `16 * (2 * r - 3 * m) ≤ 9 * n` (over `ℤ`),
   and checks `9 * 2^30 / 16 = 603,979,776`.
2. **`score_small_dyadic_le_16`:** for dyadic `N ∈ {1, 2, 4, 8, 16}` with `4 * m0 < N` and
   `r0 ≤ 3 * m0`, proves `16 * (2 * r0 - 3 * m0) ≤ 9 * N` (over `ℤ`).
3. **`improving_triple_lower_bounds`:** for `N, m, f1, f2, f3 : ℕ` with `4 * m < N`,
   `f1, f2, f3 ≤ m`, and `9 * N < 16 * (2 * (f1 + f2 + f3) - 3 * m)` (over `ℤ`), proves
   `9 * N - 16 * m < 32 * f_i` and `5 * N < 32 * f_i` for each `i`; at `N = 256` forces
   `41 ≤ f_i`; at `N = 128`, `f3 ≤ 21` forces `(m, f1, f2, f3) = (31, 31, 31, 21)`.
4. **`repeated_exponent_dyadic_gcds`:** for `N = 2^e` and `u, v : ℕ`: if `u` and `v` are both
   odd then `gcd N u + gcd N v = 2`; if `u` and `v` have opposite parity then
   `gcd N (u - v) = 1` (for `v ≤ u`) and `gcd N (u + v) = 1`.
5. **`projectivity_and_coset_caps`:** proves `b * (b - 1) ≤ 2 * (N - 1)` implies `b ≤ 16` at
   `N = 128` and `b ≤ 23` at `N = 256`; proves `4 * (N / 32) + 4 ≤ 5 * (N / 32)` for any `N ≥ 128`
   divisible by `32`; verifies `⌊3 * 128 / 22⌋ = 17` and `⌊3 * 256 / 41⌋ = 18`; and checks the
   large-span caps `128 / 2 + 10 = 74` and `256 / 2 + 10 = 138`.

This file does NOT formalize the `N = 32` or `N = 64` exclusions, the moderate/large-quotient
range `512 ≤ N ≤ 2^30`, the `mu_32` four-match projectivity census, or the finite-field
evaluation-kernel census (`3679 / 968 / 27` at `N = 128`, `21842 / 8134 / 1453 / 0` at `N = 256`)
in `scripts/probes/probe_quarter_monomial_mu128_mu256.py`.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterMonomialAllTargets

/-! ### 1. Reduction by exponent-difference gcd -/

theorem score_reduction_via_gcd (n g m0 r0 : ℕ) (hg : 0 < g)
    (hred : 16 * (2 * (r0 : ℤ) - 3 * (m0 : ℤ)) ≤ 9 * ((n / Nat.gcd n g : ℕ) : ℤ)) :
    16 * (2 * ((Nat.gcd n g * r0 : ℕ) : ℤ) - 3 * ((g * m0 : ℕ) : ℤ)) ≤ 9 * (n : ℤ) ∧
    9 * (2 ^ 30 : ℕ) / 16 = 603979776 := by
  refine ⟨?_, by norm_num⟩
  set k := Nat.gcd n g
  have hkg : (k : ℤ) ≤ (g : ℤ) := by
    exact_mod_cast Nat.le_of_dvd hg (Nat.gcd_dvd_right n g)
  have hkN : (k : ℤ) * ((n / k : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left n g)
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := Nat.cast_nonneg k
  have hm0 : (0 : ℤ) ≤ (m0 : ℤ) := Nat.cast_nonneg m0
  have hmul :
      (k : ℤ) * (16 * (2 * (r0 : ℤ) - 3 * (m0 : ℤ))) ≤
        (k : ℤ) * (9 * ((n / k : ℕ) : ℤ)) :=
    mul_le_mul_of_nonneg_left hred hk0
  have hmono : (k : ℤ) * (m0 : ℤ) ≤ (g : ℤ) * (m0 : ℤ) :=
    mul_le_mul_of_nonneg_right hkg hm0
  push_cast
  linarith

/-! ### 2. Small dyadic quotients `N ≤ 16` -/

theorem score_small_dyadic_le_16 (N m0 r0 : ℕ)
    (hN : N = 1 ∨ N = 2 ∨ N = 4 ∨ N = 8 ∨ N = 16)
    (hm : 4 * m0 < N) (hr : r0 ≤ 3 * m0) :
    16 * (2 * (r0 : ℤ) - 3 * (m0 : ℤ)) ≤ 9 * (N : ℤ) := by
  rcases hN with rfl | rfl | rfl | rfl | rfl <;> omega

/-! ### 3. Improving triple lower bounds at `N = 128, 256` -/

theorem improving_triple_lower_bounds (N m f1 f2 f3 : ℕ)
    (hm : 4 * m < N) (hf1 : f1 ≤ m) (hf2 : f2 ≤ m) (hf3 : f3 ≤ m)
    (himp : 9 * (N : ℤ) < 16 * (2 * ((f1 + f2 + f3 : ℕ) : ℤ) - 3 * (m : ℤ))) :
    (9 * (N : ℤ) - 16 * (m : ℤ) < 32 * (f3 : ℤ) ∧ 5 * (N : ℤ) < 32 * (f3 : ℤ)) ∧
    (9 * (N : ℤ) - 16 * (m : ℤ) < 32 * (f1 : ℤ) ∧ 5 * (N : ℤ) < 32 * (f1 : ℤ)) ∧
    (9 * (N : ℤ) - 16 * (m : ℤ) < 32 * (f2 : ℤ) ∧ 5 * (N : ℤ) < 32 * (f2 : ℤ)) ∧
    (N = 256 → 41 ≤ f1 ∧ 41 ≤ f2 ∧ 41 ≤ f3) ∧
    (N = 128 → f3 ≤ 21 → m = 31 ∧ f1 = 31 ∧ f2 = 31 ∧ f3 = 21) := by
  omega

/-! ### 4. Dyadic gcd bounds for repeated exponents -/

private theorem coprime_two_pow_of_odd {e x : ℕ} (hx : x % 2 = 1) :
    Nat.gcd (2 ^ e) x = 1 := by
  have h2 : Nat.Coprime 2 x := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  exact h2.pow_left e

theorem repeated_exponent_dyadic_gcds (e u v : ℕ) :
    (u % 2 = 1 → v % 2 = 1 → Nat.gcd (2 ^ e) u + Nat.gcd (2 ^ e) v = 2) ∧
    (u % 2 ≠ v % 2 → v ≤ u →
      Nat.gcd (2 ^ e) (u - v) = 1 ∧ Nat.gcd (2 ^ e) (u + v) = 1) := by
  refine ⟨fun hu hv => ?_, fun hpar hvu => ?_⟩
  · rw [coprime_two_pow_of_odd hu, coprime_two_pow_of_odd hv]
  · exact ⟨coprime_two_pow_of_odd (by omega), coprime_two_pow_of_odd (by omega)⟩

/-! ### 5. Projectivity match caps, coset caps, and arc/span bounds -/

theorem projectivity_and_coset_caps :
    (∀ b : ℕ, b * (b - 1) ≤ 2 * (128 - 1) → b ≤ 16) ∧
    (∀ b : ℕ, b * (b - 1) ≤ 2 * (256 - 1) → b ≤ 23) ∧
    (∀ N : ℕ, 128 ≤ N → 32 ∣ N → 4 * (N / 32) + 4 ≤ 5 * (N / 32)) ∧
    3 * 128 / 22 = 17 ∧
    3 * 256 / 41 = 18 ∧
    128 / 2 + 10 = 74 ∧
    256 / 2 + 10 = 138 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro b hb
    by_contra h
    have h17 : 17 ≤ b := by omega
    have h16 : 16 ≤ b - 1 := by omega
    have := Nat.mul_le_mul h17 h16
    omega
  · intro b hb
    by_contra h
    have h24 : 24 ≤ b := by omega
    have h23 : 23 ≤ b - 1 := by omega
    have := Nat.mul_le_mul h24 h23
    omega
  · intro N hN hd
    omega

end ArkLib.Research.ProximityGap.Frontier.QuarterMonomialAllTargets
