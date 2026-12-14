/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedWidths
import ArkLib.Research.ProximityGap.Frontier.GradedPullContact

/-! # Vanishing of an escaped equation on marked trajectories

The simultaneous kernel supplies contact of the restored product.
The original specialization width and the hit bound for the removed
product then force the quotient itself to vanish on each message.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
namespace ProximityGap.GradedQuotient

variable {K ι : Type*} [Field K] {r : Window} {G Q : DifferentialPolynomial K 4} {i : ℕ}

theorem width_budget (hw : Q ∈ windowSpace r G i 0) (hn : Q ≠ 0) :
    differentialWeightedDegree r.D Q + i*(differentialWeightedDegree r.D G+r.γ) < r.L := by
  obtain ⟨e,he,hm⟩ := Finset.exists_mem_eq_sup Q.support
    (MvPolynomial.support_nonempty.mpr hn) (Finsupp.weight (differentialWeight r.D))
  change differentialWeightedDegree r.D Q = e.weight (differentialWeight r.D) at hm
  have ha : e ∈ exponents r G i 0 := hw he
  rw [hm]
  exact ha.2.2.2.2

theorem trajectory (hw : Q ∈ windowSpace r G i 0) (f : Polynomial K)
    (I : Finset ι) (x z : ι → K) (m g : ι → ℕ)
    (hx : Function.Injective x) (hf : f.natDegree ≤ r.D)
    (hit : ∀ a ∈ I, f.eval (x a) = z a)
    (hg : ∀ a ∈ I, SatisfiesLocalConstraints (g a) (x a) (z a) G)
    (hg' : ∀ a ∈ I, ¬ SatisfiesLocalConstraints (g a+1) (x a) (z a) G)
    (hc : ∀ a ∈ I, SatisfiesLocalConstraints (m a) (x a) (z a) (G^i*Q))
    (hm : r.L ≤ ∑ a ∈ I, m a)
    (hb : ∑ a ∈ I, g a ≤ differentialWeightedDegree r.D G+r.γ) :
    differentialSpecialization Q f = 0 := by
  classical
  by_contra hn
  have hq : Q ≠ 0 := by
    intro he
    apply hn
    rw [he,differentialSpecialization,map_zero]
  have hs (a : ι) (ha : a ∈ I) :
      m a ≤ (differentialSpecialization Q f).rootMultiplicity (x a) + i*g a := by
    have h := pull_contact (hg a ha) (hg' a ha) (hc a ha)
    have hdiv := X_sub_C_pow_dvd_differentialSpecialization_of_contact Q f (x a) (z a)
      (hit a ha) h
    have hmult := (Polynomial.le_rootMultiplicity_iff hn).mpr hdiv
    omega
  have hsum := sum_le_sum hs
  rw [sum_add_distrib,← mul_sum] at hsum
  have htot := Polynomial.sum_rootMultiplicity_le_natDegree
    (W := differentialSpecialization Q f) (I.image x)
  rw [sum_image hx.injOn] at htot
  exact (width_budget hw hq).not_ge (hm.trans (hsum.trans (Nat.add_le_add
    (htot.trans (PolynomialDifferential.natDegree_differentialSpecialization_le Q f hf))
    (Nat.mul_le_mul_left i hb))))

#print axioms trajectory
end ProximityGap.GradedQuotient
