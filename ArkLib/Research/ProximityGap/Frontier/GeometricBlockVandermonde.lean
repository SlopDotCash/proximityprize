/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Geometric locator coefficient separation

Every coefficient of a consecutive geometric locator is nonzero below the
rotation order. Consequently sufficiently many distinct scalar rotations of
that locator separate every coefficient functional. This is the kernel-checked
algebraic input to the written exact block-rank and missing-block list theorem
in `geometric-block-list-cap.md`. The dimension duality and the sharp list cap
are written proofs, not assertions of this module.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset
namespace ProximityGap.GeometricBlockVandermonde
variable {F : Type*} [Field F]

/-- Locator of the first `m` points of a geometric progression. -/
def locator (z : F) : ℕ → F[X]
  | 0 => 1
  | m+1 => locator z m * (X-C (z^m))

@[simp] theorem locator_monic (z : F) (m : ℕ) : (locator z m).Monic := by
  induction m with
  | zero => simp [locator]
  | succ m ih => exact ih.mul (monic_X_sub_C _)

@[simp] theorem locator_degree (z : F) (m : ℕ) : (locator z m).natDegree=m := by
  induction m with
  | zero => simp [locator]
  | succ m ih =>
    rw [locator, natDegree_mul (locator_monic z m).ne_zero (monic_X_sub_C _).ne_zero]
    rw [natDegree_X_sub_C, ih]

/-- The endpoint identity for a geometric product, without division by `z`. -/
theorem rotation_identity (z : F) (m : ℕ) :
    (locator z m).comp (C z*X) * (C z*X-C (z^m)) =
      C (z^m)*(C z*X-1)*locator z m := by
  induction m with
  | zero => simp [locator]
  | succ m ih =>
    simp only [locator, mul_comp, sub_comp, X_comp, C_comp]
    calc
      ((locator z m).comp (C z*X) * (C z*X-C (z^m))) *
          (C z*X-C (z^(m+1))) =
          (C (z^m)*(C z*X-1)*locator z m) * (C z*X-C (z^(m+1))) :=
        congrArg (fun P : F[X] => P*(C z*X-C (z^(m+1)))) ih
      _ = _ := by simp only [pow_succ, C_mul]; ring

/-- A geometric locator has no zero coefficient if its length is below the
multiplicative order. This is characteristic-uniform, including small fields. -/
theorem coefficient_ne_zero (z : F) (hz : z ≠ 0) (m : ℕ)
    (horder : ∀ k : ℕ, 0<k → k≤m → z^k≠1) (j : ℕ) (hj : j≤m) :
    (locator z m).coeff j ≠ 0 := by
  apply Nat.decreasingInduction (motive := fun j _ => (locator z m).coeff j ≠ 0)
    (n := m) ?_ ?_ hj
  · intro k hk hnext hzero
    have hid := rotation_identity z m
    have hid' :
        (C z * (locator z m).comp (C z*X))*X -
          C (z^m)*(locator z m).comp (C z*X) =
        (C (z^(m+1))*locator z m)*X - C (z^m)*locator z m := by
      simp only [pow_succ, C_mul]
      linear_combination hid
    have h := congrArg (fun P : F[X] => P.coeff (k+1)) hid'
    simp only [coeff_sub, coeff_mul_X, coeff_C_mul,
      comp_C_mul_X_coeff, hzero, zero_mul, mul_zero, zero_sub] at h
    have he : z^m * (locator z m).coeff (k+1) * (z^(k+1)-1)=0 := by
      linear_combination -h
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hz) hnext)
      (sub_ne_zero.mpr (horder (k+1) (by omega) (by omega))) he
  · have ht := (locator_monic z m).coeff_natDegree
    rw [locator_degree] at ht
    rw [ht]
    exact one_ne_zero

/-- The diagonal-scaled Vandermonde row certificate. No computation of a large
matrix is required: the alleged annihilator is a polynomial with too many roots. -/
theorem rotated_locator_separates {ι : Type*} [Fintype ι]
    (m : ℕ) (z : F) (hz : z≠0)
    (horder : ∀ k : ℕ, 0<k → k≤m → z^k≠1)
    (a : ι → F) (ha : Function.Injective a) (hcard : m<Fintype.card ι)
    (w : ℕ → F)
    (hann : ∀ i, ∑ j ∈ range (m+1),
      w j * ((locator z m).comp (C (a i)*X)).coeff j = 0) :
    ∀ j≤m, w j=0 := by
  let Q : F[X] := ∑ j ∈ range (m+1), C (w j*(locator z m).coeff j)*X^j
  have hd : Q.natDegree≤m := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hj))
  have he : ∀ i, Q.eval (a i)=0 := by
    intro i
    change (evalRingHom (a i)) Q=0
    dsimp only [Q]
    rw [map_sum]
    change (∑ j ∈ range (m+1),
      (C (w j*(locator z m).coeff j)*X^j).eval (a i))=0
    simpa only [eval_mul, eval_C, eval_pow, eval_X,
      comp_C_mul_X_coeff, mul_assoc] using hann i
  have hQ : Q=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q ha he (hd.trans_lt hcard)
  intro j hj
  have hc := congrArg (fun P : F[X] => P.coeff j) hQ
  have hcoeff : Q.coeff j=w j*(locator z m).coeff j := by
    simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp [Nat.lt_succ_of_le hj]
  rw [hcoeff, coeff_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_right (coefficient_ne_zero z hz m horder j hj)

/-- Adjacent locator increments used in the sharp consecutive-hit construction. -/
def chain (A : ℕ → F[X]) (i : ℕ) : F[X] := ∑ k ∈ range i, A k

theorem chain_degree (A : ℕ → F[X]) (D i : ℕ)
    (hdeg : ∀ k < i, (A k).natDegree≤D) : (chain A i).natDegree≤D := by
  exact natDegree_sum_le_of_forall_le _ _ (by simpa using hdeg)

/-- Monic increments keep the entire message chain distinct whenever their
indices remain distinct in the ground field. -/
theorem chain_coefficient (A : ℕ → F[X]) (D i : ℕ)
    (htop : ∀ k < i, (A k).coeff D=1) : (chain A i).coeff D=(i:F) := by
  rw [chain, finsetSum_coeff]
  simp only [sum_congr rfl (fun k hk => htop k (mem_range.mp hk)), sum_const,
    card_range, nsmul_eq_mul, mul_one]

/-- Nested overlap roots ensure that every two selected chain messages agree
at their common marked sites. -/
theorem chain_eval_eq (A : ℕ → F[X]) (x : F) (i j : ℕ) (hij : i≤j)
    (hroot : ∀ k, i≤k → k<j → (A k).eval x=0) :
    (chain A i).eval x=(chain A j).eval x := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hprev := ih (fun k hki hkj => hroot k hki (by omega))
    simpa [chain, sum_range_succ, eval_add, hroot j hij (by omega)] using hprev

theorem half_predecessor_counts :
    (536870911 / 41945334 = 12) ∧
    (536870911 / 41943860 = 12) ∧
    (536870911 / 12583043 = 42) ∧
    (41*12583044 < 524287869) ∧
    (42*268435456 = 11274289152) ∧
    (549453955-6*75498258 = 96464407) ∧
    (75498258-6*12583043 = 0) ∧
    (75498259-6*12583043 = 1) := by norm_num

#print axioms chain_degree
#print axioms chain_coefficient
#print axioms chain_eval_eq
#print axioms half_predecessor_counts
#print axioms rotation_identity
#print axioms coefficient_ne_zero
#print axioms rotated_locator_separates
end ProximityGap.GeometricBlockVandermonde
