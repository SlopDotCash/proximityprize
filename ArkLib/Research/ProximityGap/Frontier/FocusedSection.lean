/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.FocusedProper

/-! # Transporting the proper section estimate from F(X) to the source ring -/
set_option autoImplicit false
open MvPolynomial PolynomialDifferential
namespace ProximityGap.FocusedGradeBudget
open GradedQuotient

variable {F K : Type*} [Field F] [Field K]

theorem jetsEval (φ : Polynomial F →+* K) (B : DifferentialPolynomial F 4)
    (f : Polynomial F) :
    eval (fun j : Fin 5 => φ (Polynomial.hasseDeriv j.val f)) (jets φ B) =
      φ (differentialSpecialization B f) := by
  rw [← differentialSpecializationHom_apply]
  induction B using MvPolynomial.induction_on with
  | C a =>
    change eval _ (MvPolynomial.map φ (optionEquivRight F (Fin 5) (C a))) = _
    rw [optionEquivRight_C, map_C, eval_C, differentialSpecializationHom_apply,
      differentialSpecialization_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul, map_mul]
    congr 1
    change eval _ (MvPolynomial.map φ (optionEquivRight F (Fin 5) (X j))) = _
    rw [differentialSpecializationHom_apply]
    cases j with
    | none => rw [optionEquivRight_X_none, map_C, eval_C, differentialSpecialization_x]
    | some j => rw [optionEquivRight_X_some, map_X, eval_X, differentialSpecialization_jet]

theorem jetsWeight (φ : Polynomial F →+* K) (B : DifferentialPolynomial F 4)
    (w : Fin 5 → ℕ) :
    weightedTotalDegree w (jets φ B) ≤ weightedTotalDegree (fun v => v.elim 0 w) B := by
  rw [← weightedTotalDegree_optionEquivRight]
  exact Finset.sup_mono (MvPolynomial.support_map_subset φ (optionEquivRight F (Fin 5) B))

variable [Algebra (Polynomial F) K] [IsFractionRing (Polynomial F) K]

theorem sectionOfGraph {H : DifferentialPolynomial F 4} {family : Finset (Polynomial F)}
    {t : Test} (hp : Prime H) (hq : 0 < weightedTotalDegree lastWt H)
    (geom : ∀ Q : MvPolynomial (Fin 5) K, ¬ jets (algebraMap (Polynomial F) K) H ∣ Q →
      weightedTotalDegree (fun _ => (1:ℕ)) Q ≤ t.spec.v →
      weightedTotalDegree (fun j => j.val) Q ≤ t.spec.W →
      (∀ f ∈ family, eval (fun j : Fin 5 => algebraMap (Polynomial F) K
        (Polynomial.hasseDeriv j.val f)) Q = 0) → family.card ≤ t.sectionCap) :
    SectionBound H family t := by
  intro B hB hv hw hall
  let φ := algebraMap (Polynomial F) K
  refine geom (jets φ B) (properJets hp hq hB) ?_ ?_ ?_
  · apply (jetsWeight φ B (fun _ => 1)).trans
    have hw' : (fun v : Option (Fin 5) => v.elim 0 (fun _ => (1:ℕ))) =
        jetDegreeWeight (d := 4) := by
      funext v
      cases v <;> rfl
    rw [hw']
    exact hv
  · apply (jetsWeight φ B (fun j => j.val)).trans
    have hw' : (fun v : Option (Fin 5) => v.elim 0 (fun j => j.val)) = orderWt := by
      funext v
      cases v <;> rfl
    rw [hw']
    exact hw
  · intro f hf
    exact (jetsEval φ B f).trans (by rw [hall f hf, map_zero])

#print axioms jetsEval
#print axioms jetsWeight
#print axioms sectionOfGraph
end ProximityGap.FocusedGradeBudget
