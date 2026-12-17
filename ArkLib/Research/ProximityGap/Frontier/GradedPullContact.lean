/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.CodingTheory.HiddenDerivative.Interpolation.Local.RemainderMap
import ArkLib.ToMathlib.Polynomial.RootMultiplicity
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.Prime.Lemmas

/-! # Cancelling a factor while keeping contact at a marked hit

If the original equation G^i Q has contact m, exact contact g for G
forces contact m-i g for Q. At each marked hit this implies an actual
root multiplicity lower bound on the differential specialization.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
namespace ProximityGap.GradedQuotient

private theorem prime_cancel {R : Type*} [CommRing R] [IsDomain R]
    {T A Q : R} {m i g : ℕ} (ht : Prime T) (ha : T^g ∣ A) (ha' : ¬ T^(g+1) ∣ A)
    (h : T^m ∣ A^i*Q) : T^(m-i*g) ∣ Q := by
  obtain ⟨B,rfl⟩ := ha
  have hn : ¬ T ∣ B := by
    intro he
    apply ha'
    rw [pow_succ]
    exact mul_dvd_mul dvd_rfl he
  by_cases hi : i*g ≤ m
  · apply ht.pow_dvd_of_dvd_mul_left (a := B^i) _ (fun h' => hn (ht.dvd_of_dvd_pow h'))
    apply (mul_dvd_mul_iff_left (pow_ne_zero (i*g) ht.ne_zero)).mp
    rw [← pow_add,Nat.add_sub_of_le hi,← mul_assoc]
    rw [mul_pow,← pow_mul,Nat.mul_comm g i,mul_assoc] at h
    rwa [mul_assoc]
  · rw [Nat.sub_eq_zero_of_le (by omega : m ≤ i*g),pow_zero]
    exact one_dvd _

variable {K : Type*} [Field K] {d m i g : ℕ}

theorem contact_iff (a z : K) (Q : DifferentialPolynomial K d) (m : ℕ) :
    SatisfiesLocalConstraints m a z Q ↔
      (X (localT d))^m ∣ normalizedLocalSubstitution d a z Q := by
  classical
  rw [← normalizedLocalConstraintAt_eq_zero_iff,normalizedLocalConstraintAt,
    LinearMap.comp_apply,AlgHom.toLinearMap_apply,truncateLocalT,
    weightedTruncation_eq_zero_iff,mem_restrictWeightedOrder]
  let F := normalizedLocalSubstitution d a z Q
  constructor
  · intro h
    change X (localT d)^m ∣ F
    rw [F.as_sum]
    apply Finset.dvd_sum
    intro e he
    have ht := h e he
    rw [weight_localTWeight] at ht
    obtain ⟨r,hr⟩ := exists_add_of_le (Finsupp.single_le_iff.mpr ht)
    refine ⟨monomial r (F.coeff e),?_⟩
    rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,← hr]
  · intro h e he
    rw [weight_localTWeight]
    obtain ⟨P,hP⟩ := h
    by_contra! hlt
    apply mem_support_iff.mp he
    rw [hP,X_pow_eq_monomial,coeff_monomial_mul']
    exact ite_eq_right (by rw [Finsupp.single_le_iff]; omega)

theorem pull_contact {G Q : DifferentialPolynomial K d} {a z : K}
    (hg : SatisfiesLocalConstraints g a z G)
    (hg' : ¬ SatisfiesLocalConstraints (g+1) a z G)
    (hc : SatisfiesLocalConstraints m a z (G^i*Q)) :
    SatisfiesLocalConstraints (m-i*g) a z Q := by
  rw [contact_iff] at hg hg' hc ⊢
  rw [map_mul,map_pow] at hc
  exact prime_cancel X_prime hg hg' hc

theorem zero_on_word {G Q : DifferentialPolynomial K d} (f : Polynomial K)
    (I : Finset K) (z : K → K) (m g : K → ℕ)
    (hit : ∀ a ∈ I, f.eval a = z a)
    (hg : ∀ a ∈ I, SatisfiesLocalConstraints (g a) a (z a) G)
    (hg' : ∀ a ∈ I, ¬ SatisfiesLocalConstraints (g a+1) a (z a) G)
    (hc : ∀ a ∈ I, SatisfiesLocalConstraints (m a) a (z a) (G^i*Q))
    (hdeg : differentialSpecialization Q f ≠ 0 →
      (differentialSpecialization Q f).natDegree + i*(∑ a ∈ I, g a) < ∑ a ∈ I, m a) :
    differentialSpecialization Q f = 0 := by
  by_contra hn
  have hsite (a : K) (ha : a ∈ I) :
      m a ≤ (differentialSpecialization Q f).rootMultiplicity a + i*g a := by
    have h := pull_contact (hg a ha) (hg' a ha) (hc a ha)
    have hdiv := X_sub_C_pow_dvd_differentialSpecialization_of_contact Q f a (z a)
      (hit a ha) h
    have hm := (Polynomial.le_rootMultiplicity_iff hn).mpr hdiv
    omega
  have h := sum_le_sum (s := I) hsite
  rw [sum_add_distrib,← mul_sum] at h
  have htot := Polynomial.sum_rootMultiplicity_le_natDegree (W := differentialSpecialization Q f) I
  have := hdeg hn
  omega

#print axioms contact_iff
#print axioms pull_contact
#print axioms zero_on_word
end ProximityGap.GradedQuotient
