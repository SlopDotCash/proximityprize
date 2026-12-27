/-
Copyright (c) 2026 Bryce Weiner, Jarett Dunn (@staccoverflow). All rights reserved.
Released under the MIT and Apache-2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Bryce Weiner, Jarett Dunn (@staccoverflow)
-/
import Mathlib.Tactic

/-!
# MultiaffineContact

Standalone algebraic and equality-case forcing checks from `multiaffine-contact.md`.
All statements are proved directly over `Nat` without extra imports.
-/

set_option autoImplicit false

namespace ArkLib.Research.ProximityGap.Frontier.MultiaffineContact

/-- Equality-case forcing in the arbitrary-multiplicity step:
if `n >= t > T_e + D - j` and `T_e >= (j + 1) * e` with `2 * e >= n - D`, `j >= 1`, `e >= 1`,
then `2 * e = n - D`, `t = n`, `T_e = (j + 1) * e`, and `(j - 1) * (e - 1) = 0`. -/
theorem equality_case_forcing (n D e j t Te : ℕ)
    (hj : 1 ≤ j) (he : 1 ≤ e) (h2e : n - D ≤ 2 * e)
    (htn : t ≤ n) (hTe : (j + 1) * e ≤ Te)
    (hstrict : Te + D - j < t) (hDn : D ≤ n) :
    2 * e = n - D ∧ t = n ∧ Te = (j + 1) * e ∧ (j - 1) * (e - 1) = 0 := by
  have hexp : (j + 1) * e = 2 * e + (j - 1) * e := by
    zify [hj]; ring
  have hprod : (j - 1) * (e - 1) + (j - 1) = (j - 1) * e := by
    zify [hj, he]; ring
  have hchain : n - 1 + (2 * e + D - n) + (j - 1) * (e - 1) ≤ Te + D - j := by
    omega
  have hzero : 2 * e + D - n = 0 ∧ (j - 1) * (e - 1) = 0 := by omega
  refine ⟨by omega, by omega, ?_, hzero.2⟩
  omega

/-- Equality-case cutoff identity: with uniform multiplicity `m >= 2`, `2 * e = n - D`,
`e >= 1`, and `(m - 2) * (e - 1) = 0`, the degree cap `L - 1 - D + (m - 1)` equals
`(m - 1) * n` where `L = m * n - m * e`. -/
theorem equality_case_degree_cap (n D e m : ℕ) (hm : 2 ≤ m) (he : 1 ≤ e) (hDn : D ≤ n)
    (h2e : 2 * e = n - D) (hje : (m - 2) * (e - 1) = 0) :
    let L := m * n - m * e
    L - 1 - D + (m - 1) = (m - 1) * n := by
  dsimp only
  have h1 : m * e ≤ m * n := Nat.mul_le_mul_left m (by omega)
  have h3 : m * n - m * e = m * (n - e) := by rw [Nat.mul_sub_left_distrib]
  rcases Nat.mul_eq_zero.mp hje with hm2 | he1
  · have hm_eq : m = 2 := by omega
    subst hm_eq
    omega
  · have he_eq : e = 1 := by omega
    subst he_eq
    have hD_eq : D = n - 2 := by omega
    have hn2 : 2 ≤ n := by omega
    have hm1 : 2 * (n - 1) ≤ m * (n - 1) := Nat.mul_le_mul_right (n - 1) hm
    have hge1 : 1 ≤ m * (n - 1) := by omega
    have hge2 : n - 2 ≤ m * (n - 1) - 1 := by omega
    rw [h3, hD_eq]
    zify [hm, (by omega : 1 ≤ m), hn2, (by omega : 1 ≤ n), hge1, hge2]
    ring

/-- Test count check from the direct matrix verifier: `6`-site `3^6 = 729` and
`4`-site `5^4 = 625`. -/
theorem verifier_assignment_counts :
    3 ^ 6 = 729 ∧ 5 ^ 4 = 625 := by
  norm_num

/-- Simple-order case: when `t_2 <= e < t_1`, `L = t_1 - e > 0`. -/
theorem simple_order_cutoff_pos (e t1 : ℕ) (h : e < t1) :
    0 < t1 - e := by
  omega

end ArkLib.Research.ProximityGap.Frontier.MultiaffineContact
