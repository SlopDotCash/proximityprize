/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

/-! # Real structure of lists on the unit circle (swarm 2026-12-16, lane 28)

Setting of `surveys/2026-11-29-list-inverse-theorem.md` §0 over `ℂ`: a centre is its syndrome
`s : ℕ → ℂ` (`Φ (X^m) = s m`, `m < N`), and an `e`-set `T` is a raw member at agreement `k + r`
(`e + r = N`) iff `∑_{i ≤ e} (Z_T)_i s(i + j) = 0` for `j < r` (`IsMember`).

For `T` on the unit circle the locator is self-inversive (`conj_coeff_locC`):
`conj ((Z_T)_i) = κ_T · (Z_T)_{e - i}` with `κ_T = ∏_{x ∈ T} (-conj x)`. Conjugating the member
conditions therefore turns them into the member conditions of the **conjugate-reversed** centre
`s' m = conj (s (N - 1 - m))`, with `j ↦ r - 1 - j`:

* `member_conjRev`: every raw member of `s` that lies on the unit circle is a raw member of `s'`,
  at every agreement `k + r` and for every finite set of sites on the circle (e.g. `μ_n`).
* `rigid_selfConj`: if the centres having a given family of members form a single complex line
  (a rigid list), its centre is conjugate-palindromic: `s' = λ s` on `[0, N)` with `‖λ‖ = 1`.

This is the global analogue of the circle lemma of the survey (Lemma 3.3: an involution with two
2-cycles on the circle preserves the circle). It is a characteristic-zero statement: over `F_p`
with `p ≡ 1 (mod n)` no field automorphism inverts `μ_n`. It bounds no list. The probe
`scripts/probes/s16_l28_real_structure.py` re-realises the maximal lists found at
`(n, k, t) = (16, 8, 10)` and `(16, 4, 6)` over `ℂ`: each is rigid and conjugate-palindromic.
-/

set_option autoImplicit false

namespace ProximityGap.S16L28

open Finset Polynomial ComplexConjugate

/-- The locator `Z_T = ∏_{x ∈ T} (X - x)` over `ℂ`. -/
noncomputable def locC (T : Finset ℂ) : ℂ[X] := ∏ x ∈ T, (X - C x)

/-- `κ_T = ∏_{x ∈ T} (-conj x)`. -/
noncomputable def kappa (T : Finset ℂ) : ℂ := ∏ x ∈ T, (-conj x)

/-- Raw member at agreement `k + r` of the centre with syndrome `s`. -/
def IsMember (s : ℕ → ℂ) (r : ℕ) (T : Finset ℂ) : Prop :=
  ∀ j < r, ∑ i ∈ range (T.card + 1), (locC T).coeff i * s (i + j) = 0

/-- The conjugate-reversed centre `s' m = conj (s (N - 1 - m))`. -/
noncomputable def conjRev (N : ℕ) (s : ℕ → ℂ) : ℕ → ℂ := fun m => conj (s (N - 1 - m))

theorem natDegree_locC (T : Finset ℂ) : (locC T).natDegree = T.card := by
  simp only [locC]
  rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C x]
  simp

theorem reverse_X_sub_C' (a : ℂ) : (X - C a).reverse = 1 - C a * X := by
  have h1 : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)
  have hX : (X : ℂ[X]).reverse = 1 := by
    have := reverse_X_mul (1 : ℂ[X])
    rw [mul_one, h1] at this
    exact this
  rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg]
  ring

theorem reverse_locC (T : Finset ℂ) : (locC T).reverse = ∏ x ∈ T, (1 - C x * X) := by
  induction T using Finset.induction_on with
  | empty => simpa [locC] using reverse_C (1 : ℂ)
  | insert a T ha ih =>
    rw [locC, prod_insert ha, reverse_mul_of_domain, ← locC, ih, prod_insert ha,
      reverse_X_sub_C']

/-- Self-inversive locators: `conj (Z_T) = κ_T · reverse (Z_T)` on the unit circle. -/
theorem map_conj_locC (T : Finset ℂ) (hT : ∀ x ∈ T, conj x * x = 1) :
    (locC T).map (starRingEnd ℂ) = C (kappa T) * (locC T).reverse := by
  rw [reverse_locC, kappa, locC, Polynomial.map_prod, map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun x hx => ?_
  have e : C (conj x) * C x = (1 : ℂ[X]) := by rw [← C_mul, hT x hx, C_1]
  simp only [Polynomial.map_sub, map_X, map_C, C_neg]
  linear_combination (-X) * e

theorem conj_coeff_locC (T : Finset ℂ) (hT : ∀ x ∈ T, conj x * x = 1) {i : ℕ}
    (hi : i ≤ T.card) : conj ((locC T).coeff i) = kappa T * (locC T).coeff (T.card - i) := by
  have h := congrArg (fun P : ℂ[X] => P.coeff i) (map_conj_locC T hT)
  simp only [coeff_map, coeff_C_mul, coeff_reverse, natDegree_locC, revAt_le hi] at h
  exact h

theorem kappa_ne_zero (T : Finset ℂ) (hT : ∀ x ∈ T, conj x * x = 1) : kappa T ≠ 0 := by
  rw [kappa, prod_ne_zero_iff]
  intro x hx h
  have := hT x hx
  rw [neg_eq_zero.mp h, zero_mul] at this
  exact zero_ne_one this

/-- **Conjugate-reversal.** A raw member on the unit circle of the centre `s` is a raw member of
the conjugate-reversed centre `s' m = conj (s (N - 1 - m))`, `N = |T| + r`. -/
theorem member_conjRev (s : ℕ → ℂ) (r : ℕ) (T : Finset ℂ) (hT : ∀ x ∈ T, conj x * x = 1)
    (h : IsMember s r T) : IsMember (conjRev (T.card + r) s) r T := by
  intro j hj
  set e := T.card with he
  have h' := h (r - 1 - j) (by omega)
  have hc := congrArg conj h'
  rw [map_sum, map_zero] at hc
  have hc2 : ∑ i ∈ range (e + 1), kappa T * ((locC T).coeff (e - i) * conj (s (i + (r - 1 - j))))
      = 0 := by
    rw [← hc]
    refine sum_congr rfl fun i hi => ?_
    rw [map_mul, conj_coeff_locC T hT (by rw [mem_range] at hi; omega)]
    ring
  rw [← mul_sum] at hc2
  have hsum := (mul_eq_zero.mp hc2).resolve_left (kappa_ne_zero T hT)
  -- reflect the summation index
  have hrefl := sum_range_reflect
    (fun i => (locC T).coeff (e - i) * conj (s (i + (r - 1 - j)))) (e + 1)
  rw [hsum] at hrefl
  rw [← hrefl]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  simp only [conjRev]
  have e1 : e - (e + 1 - 1 - i) = i := by omega
  have e2 : e + 1 - 1 - i + (r - 1 - j) = e + r - 1 - (i + j) := by omega
  rw [e1, e2]

/-- **Rigid lists are conjugate-palindromic.** If every centre having all members of a family
`L` (on the unit circle, of size `N - r`) is a multiple of `s` on `[0, N)`, and `s ≠ 0` there,
then `conj (s (N - 1 - m)) = λ s m` for `m < N` with `‖λ‖ = 1`. -/
theorem rigid_selfConj (s : ℕ → ℂ) (r N : ℕ) (L : Finset (Finset ℂ))
    (hL : ∀ T ∈ L, (∀ x ∈ T, conj x * x = 1) ∧ T.card + r = N)
    (hs : ∀ T ∈ L, IsMember s r T)
    (rigid : ∀ s' : ℕ → ℂ, (∀ T ∈ L, IsMember s' r T) → ∃ a : ℂ, ∀ m < N, s' m = a * s m)
    (hne : ∃ m < N, s m ≠ 0) :
    ∃ l : ℂ, ‖l‖ = 1 ∧ ∀ m < N, conjRev N s m = l * s m := by
  obtain ⟨a, ha⟩ := rigid (conjRev N s) fun T hT => by
    have := member_conjRev s r T (hL T hT).1 (hs T hT)
    rwa [(hL T hT).2] at this
  refine ⟨a, ?_, ha⟩
  obtain ⟨m, hm, hsm⟩ := hne
  -- apply the reversal twice
  have twice : conjRev N (conjRev N s) m = s m := by
    show conj (conj (s (N - 1 - (N - 1 - m)))) = s m
    rw [Complex.conj_conj]
    congr 1
    omega
  have via : conjRev N (conjRev N s) m = conj a * a * s m := by
    have h1 : conjRev N (conjRev N s) m = conj (conjRev N s (N - 1 - m)) := rfl
    rw [h1, ha (N - 1 - m) (by omega), map_mul]
    have h2 : conj (s (N - 1 - m)) = conjRev N s m := rfl
    rw [h2, ha m hm]
    ring
  have hone : conj a * a = 1 := by
    have : (conj a * a - 1) * s m = 0 := by linear_combination via.symm.trans twice
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hsm)
  have hn : (Complex.normSq a : ℂ) = 1 := by rw [Complex.normSq_eq_conj_mul_self, hone]
  have hn' : ‖a‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact_mod_cast hn
  nlinarith [norm_nonneg a]

#print axioms conj_coeff_locC
#print axioms member_conjRev
#print axioms rigid_selfConj

end ProximityGap.S16L28
