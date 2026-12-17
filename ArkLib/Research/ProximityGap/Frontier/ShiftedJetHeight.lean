/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ClassCapMixedChain

/-! # Scalar height retained through jet differentiation

The interpolation budget bounds scalar degree plus total jet degree. Each
jet derivative spends one unit of this budget, including in positive
characteristic when some coefficients disappear.
-/
set_option autoImplicit false
namespace ProximityGap.ShiftedJetHeight
open ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential Polynomial Finset
noncomputable section
/-- Maximum scalar coefficient degree, with value zero for the zero equation. -/
def height {R : Type*} [CommSemiring R] {d : ℕ} (Q : DifferentialPolynomial R[X] d) : ℕ :=
  Q.support.sup fun u => (Q.coeff u).natDegree
/-- The scalar degree, remaining jet degree, and derivatives already taken fit `H`. -/
def Stays {R : Type*} [CommSemiring R] {d : ℕ} (Q : DifferentialPolynomial R[X] d)
    (H z : ℕ) : Prop :=
  ∀ u ∈ Q.support, (Q.coeff u).natDegree + totalJetDegree u + z ≤ H

theorem coeff_le {R : Type*} [CommSemiring R] {d : ℕ} (Q : DifferentialPolynomial R[X] d) :
    MvPolynomial.CoeffNatDegreeLE Q (height Q) := by
  classical
  intro u
  by_cases hu : u ∈ Q.support
  · exact Finset.le_sup (f := fun u => (Q.coeff u).natDegree) hu
  · simp only [MvPolynomial.mem_support_iff, not_not] at hu
    simp [hu]

theorem Stays.height_le {R : Type*} [CommSemiring R] {d H z : ℕ}
    {Q : DifferentialPolynomial R[X] d} (hs : Stays Q H z) : height Q ≤ H - z := by
  apply Finset.sup_le
  intro u hu
  have := hs u hu
  omega

/-- A derivative improves the shifted budget by one. A smaller counter is also valid. -/
theorem Stays.step {R : Type*} [CommRing R] {d H z z' : ℕ}
    {Q : DifferentialPolynomial R[X] d} (hs : Stays Q H z)
    (j : Fin (d + 1)) (hz : z' ≤ z + 1) : Stays (separant Q j) H z' := by
  classical
  intro u hu
  have hu' : u + Finsupp.single (some j) 1 ∈ Q.support := by
    rw [MvPolynomial.mem_support_iff] at hu ⊢
    rw [separant, MvPolynomial.coeff_pderiv] at hu
    exact left_ne_zero_of_mul hu
  have ht : totalJetDegree (u + Finsupp.single (some j) 1) = totalJetDegree u + 1 := by
    simp only [totalJetDegree, map_add, Finsupp.weight_single, one_smul, jetDegreeWeight]
  have hdeg : ((separant Q j).coeff u).natDegree ≤
      (Q.coeff (u + Finsupp.single (some j) 1)).natDegree := by
    rw [separant, MvPolynomial.coeff_pderiv]
    exact (Polynomial.natDegree_mul_le ..).trans (by simp)
  have hh := hs _ hu'
  rw [ht] at hh
  omega
#print axioms coeff_le
#print axioms Stays.height_le
#print axioms Stays.step
end
end ProximityGap.ShiftedJetHeight
