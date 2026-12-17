/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring

/-! # When a rational function becomes polynomial along a power graph

A rational interpolant on fibers gives a polynomial identity on `Y = X^m`.
A nonconstant denominator would divide a nonzero resultant after
substitution. The last row of the Sylvester matrix saves the missing
degree at infinity, which is necessary at the sharp threshold.

The column weights follow the proof of
`Polynomial.natDegree_resultant_le_of_coeff_natDegree_le` in
`ArkLib.Data.Polynomial.ResultantDegree`.
-/

set_option autoImplicit false

namespace ProximityGap.McaDiagonal
open Polynomial Finset

variable {K : Type*} [Field K]

/-- The substitution separates consecutive coefficient blocks. -/
theorem graphDegree (A : K[X][X]) {m u D : ℕ} (hu : 0 < u)
    (hA : A.natDegree = u) (hd : ∀ j, (A.coeff j).natDegree ≤ D) (hm : D < m) :
    (A.eval (X^m)).natDegree = (A.coeff u).natDegree + m*u := by
  have htop : A.coeff u ≠ 0 := by
    rw [← hA]
    exact leadingCoeff_ne_zero.mpr (by intro he; simp [he] at hA; omega)
  have top : (A.coeff u * (X^m)^u).natDegree = (A.coeff u).natDegree + m*u := by
    rw [natDegree_mul htop (pow_ne_zero _ (pow_ne_zero _ X_ne_zero)),
      ← pow_mul, natDegree_X_pow]
  rw [eval_eq_sum_range' (by omega : A.natDegree < u+1), sum_range_succ]
  rw [natDegree_add_eq_right_of_natDegree_lt, top]
  rw [top]
  have pos := Nat.mul_pos (by omega : 0 < m) hu
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := m*u-1) _ _ ?_) (by omega)
  intro j hj
  have small := Nat.mul_le_mul_left m (show j+1 ≤ u from mem_range.mp hj)
  rw [Nat.mul_add, mul_one] at small
  refine natDegree_mul_le.trans ?_
  rw [← pow_mul, natDegree_X_pow]
  have := hd j
  omega

/-- Retain the saving from the unique occurrence of the top row in
each permutation. The second polynomial may have padded degree. -/
theorem leadingRow (A B : K[X][X]) {u v D d w : ℕ} (hu : 0 < u)
    (ha : ∀ i, (A.coeff i).natDegree ≤ D)
    (hb : ∀ i, (B.coeff i).natDegree ≤ D+d)
    (atop : (A.coeff u).natDegree ≤ w) (btop : (B.coeff v).natDegree ≤ w) :
    (resultant A B u v).natDegree + (D-w) ≤ u*(D+d) + v*D := by
  classical
  let M := sylvester A B u v
  let cap : Fin (u+v) → ℕ := Fin.addCases (fun _ => D+d) (fun _ => D)
  let last : Fin (u+v) := ⟨u+v-1, by omega⟩
  let cost (i : Fin (u+v)) := if i = last then D-w else 0
  have entry (i j : Fin (u+v)) : (M i j).natDegree + cost i ≤ cap j := by
    have c : cost i ≤ D := by unfold cost; split <;> omega
    cases j using Fin.addCases with
    | left k =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_left, cap]
      split_ifs with h
      · by_cases hi : i = last
        · have eq : i.val - k.val = v := by
            have hh := h.2
            have he : i.val = u+v-1 := by rw [hi]
            omega
          rw [eq]
          have := hb v
          unfold cost
          split <;> omega
        · simpa [cost, hi] using hb (i.val-k.val)
      · rw [natDegree_zero]; omega
    | right k =>
      simp only [M, sylvester, Matrix.of_apply, Fin.addCases_right, cap]
      split_ifs with h
      · by_cases hi : i = last
        · have eq : i.val - k.val = u := by
            have hh := h.2
            have he : i.val = u+v-1 := by rw [hi]
            omega
          rw [eq]
          have := ha u
          unfold cost
          split <;> omega
        · simpa [cost, hi] using ha (i.val-k.val)
      · rw [natDegree_zero]; omega
  have total : ∑ j, cap j = u*(D+d) + v*D := by
    rw [Fin.sum_univ_add]
    simp [cap]
  have saving : ∑ i, cost i = D-w := by simp [cost]
  have room : D-w ≤ u*(D+d) + v*D := by
    have h := Nat.mul_le_mul_right (D+d) (show 1 ≤ u from hu)
    rw [one_mul] at h
    omega
  suffices (resultant A B u v).natDegree ≤ u*(D+d) + v*D - (D-w) by omega
  rw [resultant, Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  change (↑↑(Equiv.Perm.sign σ) * ∏ j, M (σ j) j).natDegree ≤ _
  have h := Finset.sum_le_sum (s := univ) fun j _ => entry (σ j) j
  rw [sum_add_distrib, Equiv.sum_comp σ cost, total, saving] at h
  apply natDegree_mul_le.trans
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (by omega)

/-- A polynomial specialization forces divisibility with multiplicities. -/
theorem graphDvd (A B : K[X][X]) (z p : K[X]) {u v : ℕ} (hu : 0 < u)
    (ha : A.natDegree ≤ u) (hb : B.natDegree ≤ v)
    (he : B.eval z = A.eval z * p) :
    A.eval z ∣ resultant A B u v := by
  obtain ⟨a,b,_,_,h⟩ :=
    exists_mul_add_mul_eq_C_resultant A B ha hb (Or.inl hu.ne')
  have t := congrArg (eval z) h
  rw [eval_add, eval_mul, eval_mul, he, eval_C, mul_assoc, ← mul_add] at t
  exact ⟨a.eval z + p * b.eval z, t.symm⟩

/-- Given the coefficient bounds of the reduced interpolant, no
denominator of positive quotient degree survives specialization. -/
theorem obstruction (A B : K[X][X]) (p : K[X]) {u q d m D : ℕ}
    (hA : A.natDegree = u) (hB : B.natDegree ≤ q+u)
    (hd : D ≤ u*d) (hsmall : (q+2*u)*d < m)
    (ha : ∀ i, (A.coeff i).natDegree ≤ D)
    (hb : ∀ i, (B.coeff i).natDegree ≤ D+d)
    (top : (B.coeff (q+u)).natDegree ≤ (A.coeff u).natDegree)
    (he : B.eval (X^m) = A.eval (X^m) * p)
    (hn : resultant A B u (q+u) ≠ 0) : u = 0 := by
  by_contra h
  have hu : 0 < u := Nat.pos_of_ne_zero h
  have hm : D < m := hd.trans_lt (lt_of_le_of_lt
    (Nat.mul_le_mul_right d (show u ≤ q+2*u by omega)) hsmall)
  have low := natDegree_le_of_dvd (graphDvd A B (X^m) p hu hA.le hB he) hn
  rw [graphDegree A hu hA ha hm] at low
  have upper := leadingRow A B hu ha hb le_rfl top
  have hD := ha u
  have cnt : m*u + D ≤ u*(D+d)+(q+u)*D := by omega
  have fin : u*(D+d)+(q+u)*D ≤ (q+2*u)*d*u+D := by
    have b := Nat.mul_le_mul_left (q+2*u-1) hd
    have eq : (q+2*u-1)+1 = q+2*u := by omega
    have eq' (z : ℕ) : (q+2*u-1)*z+z = (q+2*u)*z := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, eq]
    have h₁ := eq' D
    have h₂ := eq' (u*d)
    have e₁ : u*(D+d)+(q+u)*D = (q+2*u)*D + u*d := by ring
    have e₂ : (q+2*u)*d*u = (q+2*u)*(u*d) := by ring
    rw [e₁, e₂]
    omega
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right hsmall hu)) (by omega)

#print axioms graphDegree
#print axioms leadingRow
#print axioms graphDvd
#print axioms obstruction
end ProximityGap.McaDiagonal
