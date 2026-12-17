/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ResultantListCounting

/-! # Mixed equations and highest-jet elimination

The auxiliary equation can be any mixed coefficient or differential expression.
No derivative or characteristic assumption is needed. Nonvanishing requires an
irreducible positive-highest-degree primary equation that does not divide the
auxiliary equation. The fraction-field argument follows `SecondPrimeSectionResultant`.
-/
set_option autoImplicit false
namespace ProximityGap.MixedJetElimination
open PolynomialDifferential
open JetSeparantElimination
noncomputable section
variable {F : Type*} [CommRing F] {r : ℕ}

/-- Actual-degree resultant of two equations, eliminating their common highest jet. -/
def eliminate (Q R : DifferentialPolynomial F (r + 1)) : DifferentialPolynomial F r :=
  Polynomial.resultant (presentation r Q) (presentation r R)
    (jetDegree Q (Fin.last (r + 1))) (jetDegree R (Fin.last (r + 1)))

/-- Common polynomial solutions solve the eliminated equation, including degree drops. -/
theorem common_solution (Q R : DifferentialPolynomial F (r + 1))
    (hp : 0 < jetDegree Q (Fin.last (r + 1))) (P : Polynomial F)
    (hQ : differentialSpecialization Q P = 0)
    (hR : differentialSpecialization R P = 0) :
    differentialSpecialization (eliminate Q R) P = 0 := by
  apply Polynomial.map_resultant_eq_zero_of_common_root
    (differentialSpecializationHom P).toRingHom (presentation r Q)
    (presentation r R) (by rw [presentation_degree]) (by rw [presentation_degree])
    (Or.inl hp.ne') (Polynomial.hasseDeriv (r + 1) P)
  · rwa [presentation_eval]
  · rwa [presentation_eval]

/-- The mixed Sylvester degree, with the highest-degree overlap subtracted. -/
theorem degree_le (Q R : DifferentialPolynomial F (r + 1)) :
    jetTotalDegree (eliminate Q R) ≤
      jetDegree R (Fin.last (r + 1)) * jetTotalDegree Q +
      jetDegree Q (Fin.last (r + 1)) * jetTotalDegree R -
      jetDegree Q (Fin.last (r + 1)) * jetDegree R (Fin.last (r + 1)) := by
  have h := WeightedJetResultant.sharp_degree_le jetDegreeWeight
    (presentation r Q) (presentation r R)
    (jetDegree Q (Fin.last (r + 1))) (jetDegree R (Fin.last (r + 1))) 1
    (jetTotalDegree Q) (jetTotalDegree R)
    (fun j hj => by simpa only [one_mul, jetTotalDegree] using coefficient_degree_add Q j hj)
    (fun j hj => by simpa only [one_mul, jetTotalDegree] using coefficient_degree_add R j hj)
  simpa only [Nat.mul_one, eliminate, jetTotalDegree] using h

variable {K : Type*} [Field K]

/-- Mixed elimination is nonzero whenever the auxiliary equation is independent
of the irreducible primary factor. This is valid in every characteristic. -/
theorem ne_zero {Q R : DifferentialPolynomial K (r + 1)} (hi : Irreducible Q)
    (hp : 0 < jetDegree Q (Fin.last (r + 1))) (hnd : ¬ Q ∣ R) :
    eliminate Q R ≠ 0 := by
  let A := DifferentialPolynomial K r
  let L := FractionRing A
  let φ := algebraMap A L
  let f := presentation r Q
  let g := presentation r R
  have hinj : Function.Injective φ := IsFractionRing.injective _ _
  have hfi : Irreducible f := hi.map (presentation r)
  have hfp : 0 < f.natDegree := by simpa only [f, presentation_degree] using hp
  have hfg : ¬ f ∣ g := by
    intro hd
    apply hnd
    obtain ⟨s, hs⟩ := hd
    refine ⟨(presentation r).symm s, ?_⟩
    apply (presentation r).injective
    simpa only [map_mul, AlgEquiv.apply_symm_apply] using hs
  have hprim := hfi.isPrimitive hfp.ne'
  have hirr := (hprim.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hfi
  have hd : ¬ f.map φ ∣ g.map φ :=
    fun h => hfg ((hprim.dvd_iff_fraction_map_dvd_fraction_map L).mpr h)
  have hc := (hirr.isCoprime_or_dvd (g.map φ)).resolve_right hd
  have hr := Polynomial.resultant_ne_zero (f.map φ) (g.map φ) hc
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at hr
  have hn : Polynomial.resultant f g f.natDegree g.natDegree ≠ 0 :=
    fun h => hr (by rw [h, map_zero])
  simpa only [f,g,presentation_degree,eliminate] using hn

open ReedSolomon.HiddenDerivative in
/-- Actual common solution families are counted one derivative order lower.
The numerical bound uses the sharp mixed resultant degree. -/
theorem common_card {n A : ℕ} {Q R : DifferentialPolynomial K (r + 1)}
    (hi : Irreducible Q) (hp : 0 < jetDegree Q (Fin.last (r + 1))) (hnd : ¬ Q ∣ R)
    (k K₀ B : ℕ) (hK : r < K₀) (hkK : k ≤ K₀)
    (domain : Fin n ↪ K) (received : Fin n → K) (hkA : k ≤ A) (hAn : A ≤ n)
    (hB : jetDegree R (Fin.last (r + 1)) * jetTotalDegree Q +
      jetDegree Q (Fin.last (r + 1)) * jetTotalDegree R -
      jetDegree Q (Fin.last (r + 1)) * jetDegree R (Fin.last (r + 1)) ≤ B)
    (hchar : ringChar K = 0 ∨ max (K₀ - 1) B < ringChar K)
    (S : Finset (Polynomial K))
    (hS : ∀ P ∈ S, P ∈ directJetAgreementSolutions Q domain received k A ∧
      differentialSpecialization R P = 0) :
    (S.card : ℚ) ≤ (B:ℚ) ^ 2 * dimensionSensitiveIncidenceProduct n A k 1 r *
      (1 + 2 * K₀ * (B - 1) : ℕ) ^ r := by
  have hd := (degree_le Q R).trans hB
  have hb := ResultantListCounting.finite_common (eliminate Q R) (ne_zero hi hp hnd)
    K₀ k B hK hkK domain received hkA hAn hd hchar S (by
      intro P hP
      have h := hS P hP
      exact ⟨common_solution Q R hp P h.1.1 h.2,h.1.2⟩)
  have hd' : (jetTotalDegree (eliminate Q R) : ℚ) ≤ B := by exact_mod_cast hd
  have hprod := dimensionSensitiveIncidenceProduct_nonneg n A k 1 r
  calc
    _ ≤ (B:ℚ) * (dimensionSensitiveIncidenceProduct n A k 1 r * B *
      (1 + 2 * K₀ * (B - 1) : ℕ) ^ r) := hb.trans (mul_le_mul_of_nonneg_right hd' (by positivity))
    _ = _ := by ring

#print axioms common_card
#print axioms common_solution
#print axioms degree_le
#print axioms ne_zero
end
end ProximityGap.MixedJetElimination
