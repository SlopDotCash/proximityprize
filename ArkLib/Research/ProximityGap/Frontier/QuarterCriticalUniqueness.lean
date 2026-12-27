/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# QuarterCriticalUniqueness

Standalone algebraic and degree-bound checks from `quarter-critical-uniqueness.md`.
All statements are proved directly over `Nat` and `CommRing` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.QuarterCriticalUniqueness

/-- Eigenvalue equation of the order-3 automorphism `delta`: if `d^2 + d + 1 = 0`, then
`d^3 = 1`. -/
theorem delta_order_three {R : Type*} [CommRing R] (d : R) (hd : d ^ 2 + d + 1 = 0) :
    d ^ 3 = 1 := by
  linear_combination (d - 1) * hd

/-- Pullback scaling identity: if `t = lam * m` and `m = lam * t` with `m != 0`, then
`lam^2 = 1` over any integral domain. -/
theorem scalar_pullback_sq_one {R : Type*} [CommRing R] [IsDomain R] (m t lam : R)
    (hm : m ≠ 0) (h1 : t = lam * m) (h2 : m = lam * t) : lam ^ 2 = 1 := by
  have hmul : m * (lam ^ 2 - 1) = 0 := by
    linear_combination -h2 - lam * h1
  have hzero : lam ^ 2 - 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hm
  linear_combination hzero

/-- Parallelogram identity for the endomorphism degrees:
`(f + g)^2 + (f - g)^2 = 2 * f^2 + 2 * g^2`. -/
theorem parallelogram_degree_identity {R : Type*} [CommRing R] (f g : R) :
    (f + g) ^ 2 + (f - g) ^ 2 = 2 * f ^ 2 + 2 * g ^ 2 := by
  ring

/-- Inseparability exclusion: if `deg(f + g) + deg(f - g) <= 4 * m` and `p > 4 * m`, then
neither map can have degree `>= p` when it is nonconstant; here we verify `4 * m < p` implies
any `d <= 4 * m` satisfies `d < p`. -/
theorem inseparable_degree_excluded (d m p : ℕ) (hd : d ≤ 4 * m) (hp : 4 * m < p) :
    d < p := by
  omega

/-- Binary form degree of the ramification numerator `P' * Q - P * Q'` when `deg P, deg Q <= m`:
`2 * m - 2`. -/
theorem ramification_form_degree (m : ℕ) (hm : 1 ≤ m) :
    (m - 1) + m = 2 * m - 1 ∧ (2 * m - 1) - 1 = 2 * m - 2 := by
  omega

/-- Faithful permutation of three parts by a dyadic group `G`:
any power of 2 dividing `|S_3| = 6` is at most `2`, and if `4 <= |G|` then the kernel has
size at least `2`. -/
theorem dyadic_kernel_lower_bound (g im ker : ℕ)
    (hdiv : g = im * ker) (him : im ∣ 6) (hpow : ∃ k, im = 2 ^ k) (hg : 4 ≤ g) :
    2 ≤ ker := by
  rcases hpow with ⟨k, rfl⟩
  have hle : 2 ^ k ≤ 2 := by
    by_contra hgt
    have hk : 2 ≤ k := by
      by_contra hlt
      have : k ≤ 1 := by omega
      interval_cases k <;> norm_num at hgt
    have h4 : 4 ∣ 2 ^ k := by
      have : 2 ^ k = 4 * 2 ^ (k - 2) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, show 2 + (k - 2) = k by omega]
      exact ⟨2 ^ (k - 2), this⟩
    have : 4 ∣ 6 := dvd_trans h4 him
    norm_num at this
  nlinarith

end ArkLib.Research.ProximityGap.Frontier.QuarterCriticalUniqueness
