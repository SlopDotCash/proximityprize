/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.MixedJetDescent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Finsupp.Weight

/-!
# Coarse jet degree and exact division

The coefficient variable has weight one and each jet has weight D. A lift
to one polynomial variable records the weight in its exponent, retaining
the jet monomial as a marker in the coefficient ring. This prevents
cancellation between distinct jet exponents.
-/

noncomputable section
namespace ProximityGap.CoarseJetDegree
open MvPolynomial Finset MixedJetDescent

variable {F : Type*} [Field F] {D L : ℕ}
local notation "Eqn" => MvPolynomial ℕ (Polynomial F)
variable {P Q : MvPolynomial ℕ (Polynomial F)}

/-- Maximum of the actual coarse support weights, with degree zero for zero. -/
def degree (D : ℕ) (Q : Eqn) : ℕ :=
  Q.support.sup fun e => (Q.coeff e).natDegree + e.degree * D

private def lift (D : ℕ) : Eqn →+* Polynomial (MvPolynomial ℕ F) :=
  eval₂Hom (Polynomial.mapRingHom C) fun i =>
    Polynomial.X ^ D * Polynomial.C (X i)

private theorem lift_monomial (D : ℕ) (e : ℕ →₀ ℕ) (q : Polynomial F) :
    lift D (monomial e q) = (q * Polynomial.X ^ (e.degree * D)).map C *
      Polynomial.C (monomial e 1 : MvPolynomial ℕ F) := by
  rw [lift, eval₂Hom_monomial, Polynomial.coe_mapRingHom, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, mul_assoc, monic_monomial_eq, map_finsuppProd]
  simp only [Finsupp.prod, mul_pow, prod_mul_distrib, map_pow, ← pow_mul, prod_pow_eq_pow_sum,
    Finsupp.degree_apply, ← sum_mul, Nat.mul_comm D]

private theorem read_monomial (D n : ℕ) (e b : ℕ →₀ ℕ) (q : Polynomial F) :
    ((lift D (monomial b q)).coeff n).coeff e =
      if b = e then (q * Polynomial.X ^ (b.degree * D)).coeff n else 0 := by
  rw [lift_monomial, Polynomial.coeff_mul_C, Polynomial.coeff_map,
    coeff_C_mul, coeff_monomial]
  split <;> simp

private theorem read (D n : ℕ) (e : ℕ →₀ ℕ) (Q : Eqn) :
    ((lift D Q).coeff n).coeff e =
      (Q.coeff e * Polynomial.X ^ (e.degree * D)).coeff n := by
  conv_lhs => rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, coeff_sum]
  simp only [read_monomial, sum_ite_eq']
  split
  · rfl
  · rename_i h
    simp [notMem_support_iff.mp h]

private theorem detect (D : ℕ) {e : ℕ →₀ ℕ} (h : e ∈ Q.support) :
    (lift D Q).coeff ((Q.coeff e).natDegree + e.degree * D) ≠ 0 := by
  intro he
  have c := read D ((Q.coeff e).natDegree + e.degree * D) e Q
  rw [he, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, Polynomial.coeff_mul_X_pow, Polynomial.coeff_natDegree] at c
  exact Polynomial.leadingCoeff_ne_zero.mpr (mem_support_iff.mp h) c.symm

private theorem lift_ne (D : ℕ) (h : Q ≠ 0) : lift D Q ≠ 0 := by
  obtain ⟨e, he⟩ := support_nonempty.mpr h
  intro z
  exact detect D he (by rw [z, Polynomial.coeff_zero])

private theorem degree_eq (D : ℕ) (Q : Eqn) : degree D Q = (lift D Q).natDegree := by
  apply le_antisymm
  · unfold degree
    exact Finset.sup_le_iff.mpr fun _ he => Polynomial.le_natDegree_of_ne_zero (detect D he)
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    ext e
    rw [read, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases he : e ∈ Q.support
    · have h : (Q.coeff e).natDegree + e.degree * D ≤ degree D Q :=
        le_sup (f := fun b => (Q.coeff b).natDegree + b.degree * D) he
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        (Polynomial.natDegree_mul_le.trans_lt (by rw [Polynomial.natDegree_X_pow]; omega))
    · simp [notMem_support_iff.mp he]

theorem degree_mul (D : ℕ) (hp : P ≠ 0) (hq : Q ≠ 0) :
    degree D (P * Q) = degree D P + degree D Q := by
  rw [degree_eq, map_mul, Polynomial.natDegree_mul (lift_ne D hp) (lift_ne D hq),
    degree_eq, degree_eq]

private theorem degree_C (D : ℕ) (q : Polynomial F) :
    degree D (C q : Eqn) = q.natDegree := by
  classical
  by_cases hz : q = 0
  · simp [degree, hz]
  simp [degree, support_C, hz]

private theorem degree_X (D i : ℕ) : degree D (X i : Eqn) = D := by
  simp [degree, support_X, Finsupp.degree_single]

private theorem degree_add (D : ℕ) (P Q : Eqn) :
    degree D (P + Q) ≤ max (degree D P) (degree D Q) := by
  rw [degree_eq, map_add, degree_eq, degree_eq]
  exact Polynomial.natDegree_add_le _ _

theorem degree_lt (b : Below D L Q) (nz : Q ≠ 0) : degree D Q < L := by
  induction b with
  | zero => contradiction
  | coeff q h => rwa [degree_C]
  | @add L P Q _ _ hp hq =>
    by_cases z : P = 0
    · rw [z, zero_add] at nz ⊢
      exact hq nz
    by_cases w : Q = 0
    · rw [w, add_zero] at nz ⊢
      exact hp nz
    exact (degree_add D P Q).trans_lt (max_lt (hp z) (hq w))
  | jet i _ ih =>
    have z := left_ne_zero_of_mul nz
    rw [degree_mul D z (right_ne_zero_of_mul nz), degree_X]
    exact Nat.add_lt_add_right (ih z) _

private theorem below_monomial (e : ℕ →₀ ℕ) (q : Polynomial F) :
    ∀ L, (monomial e q : Eqn) ≠ 0 → degree D (monomial e q) < L →
      Below D L (monomial e q) := by
  refine induction_on_monomial (motive := fun P : Eqn => ∀ L, P ≠ 0 →
    degree D P < L → Below D L P) ?_ ?_ e q
  · intro a L _ h
    rw [degree_C] at h
    exact .coeff _ h
  · intro P i ih L nz h
    have z := left_ne_zero_of_mul nz
    rw [degree_mul D z (right_ne_zero_of_mul nz), degree_X] at h
    have b := (ih (L - D) z (by omega)).jet i
    rwa [Nat.sub_add_cancel (by omega : D ≤ L)] at b

/-- For a nonzero polynomial the inductive support bound is exactly strict
comparison of the coarse degree with the cutoff. -/
theorem below_iff (nz : Q ≠ 0) : Below D L Q ↔ degree D Q < L := by
  classical
  refine ⟨fun b => degree_lt b nz, fun h => ?_⟩
  rw [Q.as_sum]
  suffices aux : ∀ s : Finset (ℕ →₀ ℕ), s ⊆ Q.support →
      Below D L (∑ e ∈ s, monomial e (Q.coeff e)) from aux _ (Subset.refl _)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; rw [sum_empty]; exact .zero
  | @insert e s he ih =>
    intro sub
    have mem := sub (mem_insert_self e s)
    have c := mem_support_iff.mp mem
    rw [sum_insert he]
    refine .add (below_monomial e _ _ (by simpa using c) ?_)
      (ih fun i hi => sub (mem_insert_of_mem hi))
    have b : (Q.coeff e).natDegree + e.degree * D ≤ degree D Q :=
      le_sup (f := fun i => (Q.coeff i).natDegree + i.degree * D) mem
    simpa [degree, support_monomial, c] using b.trans_lt h

/-- The least positive cutoff for a nonzero factor is its actual degree plus one. -/
theorem below_degree (D : ℕ) (Q : Eqn) : Below D (degree D Q + 1) Q := by
  by_cases nz : Q = 0
  · subst Q; exact .zero
  exact (below_iff nz).mpr (Nat.lt_succ_self _)

/-- A nonzero removed divisor reduces the strict support cutoff by its full degree. -/
theorem quotient (hp : P ≠ 0) (primary : Below D L (P * Q)) :
    Below D (L - degree D P) Q := by
  by_cases hq : Q = 0
  · subst Q; exact .zero
  have h := degree_lt primary (mul_ne_zero hp hq)
  rw [degree_mul D hp hq] at h
  exact (below_iff hq).mpr (by omega)

variable {ι : Type*} {s : Finset ι} {H : ι → MvPolynomial ℕ (Polynomial F)}

/-- The product degree counts each exponent, including repeated factors. -/
theorem degree_product (D : ℕ) (e : ι → ℕ) (nonzero : ∀ i ∈ s, H i ≠ 0) :
    degree D (∏ i ∈ s, H i ^ e i) = ∑ i ∈ s, e i * degree D (H i) := by
  rw [degree_eq, map_prod, Polynomial.natDegree_prod s (fun i => lift D (H i ^ e i)) (fun i hi =>
    lift_ne D (pow_ne_zero _ (nonzero i hi)))]
  refine sum_congr rfl fun i _ => ?_
  rw [map_pow, Polynomial.natDegree_pow, degree_eq]

/-- Both support hypotheses of simultaneous contact division follow from the
primary cutoff when each factor is charged its actual coarse degree. -/
theorem quotient_product (e : ι → ℕ) (nonzero : ∀ i ∈ s, H i ≠ 0)
    (primary : Below D L ((∏ i ∈ s, H i ^ e i) * Q)) :
    Below D (L - ∑ i ∈ s, e i * degree D (H i)) Q ∧
      ∀ i ∈ s, Below D (degree D (H i) + 1) (H i) := by
  rw [← degree_product D e nonzero]
  exact ⟨quotient (prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (nonzero i hi)) primary,
    fun i _ => below_degree D (H i)⟩

#print axioms degree_mul
#print axioms below_iff
#print axioms quotient_product

end ProximityGap.CoarseJetDegree
