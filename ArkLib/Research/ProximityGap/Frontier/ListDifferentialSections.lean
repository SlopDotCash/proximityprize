/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# How many scalar messages solve a polynomial differential equation?

We bound the number of distinct polynomial solutions of
$B(X) f'(X)=A(X,f(X))$ in large characteristic. Coefficients in X
have no degree restriction. In particular clearing arbitrary rational
coefficients in X is allowed.
-/

set_option autoImplicit false
namespace ProximityGap.ListDifferentialSections
open Polynomial

variable {K : Type*} [Field K]

/-- Differentiate the coefficients in X, holding the outer variable fixed. -/
noncomputable def dx (Q : Polynomial (Polynomial K)) : Polynomial (Polynomial K) :=
  ∑ i ∈ Q.support, C (derivative (Q.coeff i)) * X ^ i

theorem dx_degree (Q : Polynomial (Polynomial K)) : (dx Q).natDegree ≤ Q.natDegree := by
  unfold dx
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (by
    rw [natDegree_X_pow]
    exact le_natDegree_of_mem_supp _ hi)

theorem chain (Q : Polynomial (Polynomial K)) (f : Polynomial K) :
    derivative (Q.eval f) = (dx Q).eval f + (derivative Q).eval f * derivative f := by
  rw [eval_eq_sum, derivative_eval]
  simp only [dx, Polynomial.sum, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C,
    derivative_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_mul, derivative_pow, map_natCast]
  ring

/-- The h-th equation represents B^h times the h-th derivative on a solution. -/
noncomputable def jet (A : Polynomial (Polynomial K)) (B : Polynomial K) :
    ℕ → Polynomial (Polynomial K)
  | 0 => X
  | h+1 =>
    let Q := jet A B h
    (C B * dx Q - C ((h : Polynomial K) * derivative B) * Q) + A * derivative Q

theorem jet_eval (A : Polynomial (Polynomial K)) (B f : Polynomial K)
    (sol : A.eval f = B * derivative f) (h : ℕ) :
    (jet A B h).eval f = B ^ h * (derivative^[h] f) := by
  induction h with
  | zero => simp [jet]
  | succ h ih =>
    have step := congrArg derivative ih
    rw [chain, derivative_mul, derivative_pow, map_natCast] at step
    rw [Function.iterate_succ_apply']
    simp only [jet, eval_add, eval_sub, eval_mul, eval_C, sol, ih]
    have aux : B * ((h : Polynomial K) * B^(h-1) * derivative B) =
        (h : Polynomial K) * derivative B * B^h := by
      cases h with
      | zero => simp
      | succ h => rw [Nat.succ_sub_one, pow_succ]; ring
    linear_combination (norm := ring) B * step + (derivative^[h] f) * aux

private theorem outer_degree (Q : Polynomial (Polynomial K)) (hd : 0 < Q.natDegree)
    (hc : (Q.natDegree : Polynomial K) ≠ 0) :
    (derivative Q).natDegree = Q.natDegree - 1 ∧ derivative Q ≠ 0 := by
  have hp : Q ≠ 0 := by
    intro e
    simp [e] at hd
  have hn : (derivative Q).coeff (Q.natDegree-1) ≠ 0 := by
    rw [coeff_derivative, Nat.sub_add_cancel hd, ← Nat.cast_add_one, Nat.sub_add_cancel hd]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) hc
  exact ⟨le_antisymm (natDegree_derivative_le Q) (le_natDegree_of_ne_zero hn),
    fun e => hn (by rw [e, coeff_zero])⟩

theorem jet_degree (A : Polynomial (Polynomial K)) (B : Polynomial K)
    (ha : 2 ≤ A.natDegree) (h : ℕ)
    (hc : ∀ d : ℕ, 0 < d → d < 1+h*(A.natDegree-1) → (d : Polynomial K) ≠ 0) :
    (jet A B h).natDegree = 1+h*(A.natDegree-1) := by
  induction h with
  | zero => simp [jet]
  | succ h ih =>
    rw [Nat.succ_mul] at hc ⊢
    have old := ih (fun d hd hu => hc d hd (by omega))
    let Q := jet A B h
    change Q.natDegree = _ at old
    obtain ⟨od, nz⟩ := outer_degree Q (by omega) (hc _ (by omega) (by omega))
    have an : A ≠ 0 := by
      intro e
      simp [e] at ha
    have high : (A * derivative Q).natDegree = A.natDegree + (Q.natDegree-1) := by
      rw [natDegree_mul an nz, od]
    have low : (C B * dx Q - C ((h : Polynomial K) * derivative B) * Q).natDegree
        ≤ Q.natDegree :=
      (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
        (dx_degree Q)) (natDegree_C_mul_le _ _))
    change ((C B * dx Q - C ((h : Polynomial K) * derivative B) * Q)
      + A * derivative Q).natDegree = _
    rw [natDegree_add_eq_right_of_natDegree_lt (lt_of_le_of_lt low (by omega)), high]
    omega

/-- Population bound for polynomial messages, without using any evaluation sites.
The denominator B can have arbitrary zeros on the physical grid. -/
theorem card_le {ι : Type*} [Fintype ι] (f : ι → Polynomial K)
    (hinj : Function.Injective f) (k : ℕ) (hdeg : ∀ i, (f i).natDegree < k)
    (A : Polynomial (Polynomial K)) (B : Polynomial K)
    (ha : 2 ≤ A.natDegree) (sol : ∀ i, A.eval (f i) = B * derivative (f i))
    (p : ℕ) [CharP K p] (large : 1 + k * (A.natDegree - 1) ≤ p) :
    Fintype.card ι ≤ 1+k*(A.natDegree-1) := by
  have ch : ∀ d : ℕ, 0 < d → d < 1+k*(A.natDegree-1) → (d : Polynomial K) ≠ 0 := by
    intro d hd hu bad
    have z : (d : K) = 0 := by
      simpa only [eval_natCast, eval_zero] using congrArg (eval (0 : K)) bad
    exact (Nat.not_le.mpr (lt_of_lt_of_le hu large))
      (Nat.le_of_dvd hd ((CharP.cast_eq_zero_iff K p d).mp z))
  have deg := jet_degree A B ha k ch
  by_contra! big
  have zero : jet A B k = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj _ (deg.trans_lt big)
    intro i
    rw [jet_eval A B (f i) (sol i), iterate_derivative_eq_zero (hdeg i), mul_zero]
  rw [zero, natDegree_zero] at deg
  omega

/-- The nonlinear polynomial vector field obstruction for a sublist at
the eighth-rate dimension and the minimum population used in the height proof. -/
theorem eighth {ι : Type*} [Fintype ι] (f : ι → Polynomial K)
    (hinj : Function.Injective f) (hdeg : ∀ i, (f i).natDegree < 2 ^ 27)
    (pop : 2 ^ 126 ≤ Fintype.card ι)
    (A : Polynomial (Polynomial K)) (B : Polynomial K)
    (ha : 2 ≤ A.natDegree) (sol : ∀ i, A.eval (f i) = B * derivative (f i))
    (p : ℕ) [CharP K p] (large : 2 ^ 254 < p) :
    2^99 < A.natDegree := by
  by_contra! small
  have bound : 1+2^27*(A.natDegree-1) < 2^126 := by omega
  have upper := card_le f hinj (2^27) hdeg A B ha sol p (by omega)
  omega

#print axioms dx_degree
#print axioms chain
#print axioms jet_eval
#print axioms jet_degree
#print axioms card_le
#print axioms eighth

end ProximityGap.ListDifferentialSections
