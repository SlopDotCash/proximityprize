/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Expand

/-!
# Full-fibre agreement as vector agreement on the quotient

The basic fibre equivalence is already present in
`CarbonListSmoothFoldedRigidity`; it is reproved here with minimal imports
and is not claimed as new. The new algebraic result splits every lifted
locator relation into independent residue relations.

The receiver is arbitrary on each fibre. Interpolating its `d` values gives
`d` receiver coordinates on the quotient. Agreement on the entire fibre is
equivalent to simultaneous agreement of all residue-polynomial coordinates.
This is not a descent assumption on the receiver or on the message.
The exact lifted rank formula and structured production list counts are
written in `multi-run-fibre-safety.md`.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset
namespace ProximityGap.FibreRunDescent
variable {F : Type*} [Field F]

/-- Reassemble polynomial residue classes modulo `d`. -/
def assemble (d : ℕ) (A : ℕ → F[X]) : F[X] :=
  ∑ r ∈ range d, X^r * (A r).comp (X^d)

theorem assemble_eval (d : ℕ) (A : ℕ → F[X]) (x : F) :
    (assemble d A).eval x=∑ r ∈ range d, x^r*(A r).eval (x^d) := by
  simp only [assemble, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_comp]

/-- Degree below `dk` follows from degree below `k` in every residue class. -/
theorem assemble_degree (d k : ℕ) (hd : 0<d) (hk : 0<k) (A : ℕ → F[X])
    (hA : ∀ r<d, (A r).natDegree<k) : (assemble d A).natDegree<d*k := by
  have hdeg : (assemble d A).natDegree≤d*k-1 := by
    apply natDegree_sum_le_of_forall_le
    intro r hr
    have hr' : r<d := mem_range.mp hr
    have ha := hA r hr'
    have hc : ((A r).comp (X^d)).natDegree≤(A r).natDegree*d := by
      simpa using (natDegree_comp_le (p := A r) (q := (X^d : F[X])))
    have ht : (X^r*(A r).comp (X^d)).natDegree≤r+(A r).natDegree*d :=
      natDegree_mul_le.trans (by simpa using Nat.add_le_add_left hc r)
    have hh : (A r).natDegree+1≤k := by omega
    have hm := Nat.mul_le_mul_right d hh
    have hlt : (X^r*(A r).comp (X^d)).natDegree<d*k := by nlinarith
    omega
  have hpos := Nat.mul_pos hd hk
  omega

/-- An arbitrary receiver on a complete fibre can be represented by a degree
below `d` interpolation row. Matching all fibre values is equivalent to
matching every coefficient of that row on the quotient. -/
theorem fibre_agreement_iff (d : ℕ) (hd : 0<d) (A : ℕ → F[X])
    (x : Fin d → F) (hx : Function.Injective x) (y : F)
    (hfibre : ∀ i, (x i)^d=y) (b : ℕ → F) :
    (∀ i, (assemble d A).eval (x i)=∑ r ∈ range d, (x i)^r*b r) ↔
      ∀ r<d, (A r).eval y=b r := by
  constructor
  · intro hfit
    let Q : F[X] := ∑ r ∈ range d, C ((A r).eval y-b r)*X^r
    have hdeg : Q.natDegree≤d-1 := by
      apply natDegree_sum_le_of_forall_le
      intro r hr
      exact (natDegree_C_mul_le _ _).trans (by simpa using (show r≤d-1 by
        have := mem_range.mp hr
        omega))
    have hroot : ∀ i, Q.eval (x i)=0 := by
      intro i
      have hi := hfit i
      rw [assemble_eval] at hi
      simp only [hfibre i] at hi
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
      simp_rw [sub_mul, mul_comm ((A _).eval y) (x i ^ _), mul_comm (b _) (x i ^ _)]
      rw [sum_sub_distrib, hi, sub_self]
    have hQ : Q=0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hx hroot
      (by simp only [Fintype.card_fin]; omega)
    intro r hr
    have hc := congrArg (fun P : F[X] => P.coeff r) hQ
    have hcoeff : Q.coeff r=(A r).eval y-b r := by
      simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      simp [hr]
    rw [hcoeff, coeff_zero] at hc
    exact sub_eq_zero.mp hc
  · intro hfit i
    rw [assemble_eval]
    apply sum_congr rfl
    intro r hr
    rw [hfibre i, hfit r (mem_range.mp hr)]

/-- A coefficient in residue `r` comes from exactly the `r`-th component. -/
theorem assemble_coeff (d : ℕ) (hd : 0<d) (A : ℕ → F[X]) (r k : ℕ) (hr : r<d) :
    (assemble d A).coeff (k*d+r)=(A r).coeff k := by
  rw [assemble, finsetSum_coeff, sum_eq_single r]
  · rw [coeff_X_pow_mul, ← expand_eq_comp_X_pow, coeff_expand_mul hd]
  · intro j hj hjr
    have hjd : j<d := mem_range.mp hj
    rw [coeff_X_pow_mul']
    split_ifs with hjn
    · rw [← expand_eq_comp_X_pow, coeff_expand hd]
      have hnd : ¬ d ∣ k*d+r-j := by
        intro hv
        have hsum : k*d+r=(k*d+r-j)+j := by omega
        have hm := congrArg (fun a : ℕ => a%d) hsum
        simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_self, mul_zero, Nat.zero_mod,
          zero_add, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hjd,
          Nat.mod_eq_zero_of_dvd hv] at hm
        exact hjr hm.symm
      simp [hnd]
    · rfl
  · simp [mem_range.mpr hr]

/-- Reassembly is injective on the first `d` residue components. -/
theorem assemble_eq_zero_iff (d : ℕ) (hd : 0<d) (A : ℕ → F[X]) :
    assemble d A=0 ↔ ∀ r<d, A r=0 := by
  constructor
  · intro ha r hr
    ext k
    have h := congrArg (fun P : F[X] => P.coeff (k*d+r)) ha
    simpa [assemble_coeff d hd A r k hr] using h
  · intro ha
    apply sum_eq_zero
    intro r hr
    simp [ha r (mem_range.mp hr)]

/-- Arbitrary polynomial cofactors split every full-fibre locator relation
into independent relations on the quotient. This is the kernel identity
underlying the new exact sum-of-ranks formula. -/
theorem lifted_relation_iff {I : Type*} (S : Finset I) (d : ℕ) (hd : 0<d)
    (A : I → ℕ → F[X]) (P : I → F[X]) :
    (∑ i ∈ S, assemble d (A i)*(P i).comp (X^d))=0 ↔
      ∀ r<d, (∑ i ∈ S, A i r * P i)=0 := by
  have hid : (∑ i ∈ S, assemble d (A i)*(P i).comp (X^d)) =
      assemble d (fun r => ∑ i ∈ S, A i r*P i) := by
    simp only [assemble, sum_mul, Polynomial.sum_comp, mul_comp, mul_sum, mul_assoc]
    exact sum_comm
  rw [hid, assemble_eq_zero_iff d hd]

/-- Production quotient ceiling arithmetic, including the first nontrivial
quotient and the all-support 128-site quotient. -/
theorem quotient_parameters :
    (549453955+2-1)/2=274726978 ∧
    (549453955+8388608-1)/8388608=66 ∧
    (536870912/8388608=64) ∧
    (1073741824/8388608=128) ∧
    (536870912/2-1)/((549453955+2-1)/2-536870912/2)=42 ∧
    (128).choose 64 / (66).choose 64 < 154095187621958656428822154526901524485 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- All dyadic fibre sizes preserve the sparse eight-run local certificate.
The entire scale/order union has exactly `2^29` chart choices. -/
theorem all_scale_parameters :
    (∀ j : Fin 30, let d:=2^j.val; let q:=1073741824/d;
      let g:=(549453955+d-1)/d-536870912/d+1;
      let s:=100000/d; let w:=(2937187+d-1)/d;
      s<g ∧ q≤366*w ∧ 17*8*(w-1)≤2*(g-s)*(17-1)) ∧
    (∑ j ∈ range 30, max 1 ((1073741824/2^j)/4))=536870912 ∧
    (∑ j ∈ range 30, max 1 ((1073741824/2^j)/4) *
      max 1 ((1073741824/2^j-536870912/2^j-1) /
        ((549453955+2^j-1)/2^j-536870912/2^j)))=22548572972 := by
  decide +kernel

/-- Ordinary agreement-subset packing covers every support on quotients of
size at most 128. This is an additional summand, not a restriction to runs. -/
theorem coarse_support_counts :
    (∑ j ∈ range 7, let q:=128/2^j; let d:=8388608*2^j;
      q.choose (q/2) / ((549453955+d-1)/d).choose (q/2)) =
      11166035450782323070049490449181465 ∧
    124982608495721577657334741512644198400 +
      11166035450782323070049490449181465 =
      124993774531172359980404791003093379865 ∧
    124993774531172359980404791003093379865 <
      154095187621958656428822154526901524485 ∧
    151648842985126888711886306397866842677 -
      124993774531172359980404791003093379865 =
      26655068453954528731481515394773462812 ∧
    1729*154095187621958656428822154526901524485 <
      10000*26655068453954528731481515394773462812 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

#print axioms coarse_support_counts
#print axioms assemble_coeff
#print axioms assemble_eq_zero_iff
#print axioms lifted_relation_iff
#print axioms assemble_eval
#print axioms assemble_degree
#print axioms fibre_agreement_iff
#print axioms quotient_parameters
#print axioms all_scale_parameters
end ProximityGap.FibreRunDescent
