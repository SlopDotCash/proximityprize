/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.SectionPrime
import ArkLib.Research.ProximityGap.Frontier.SectionSmoothPopulation

/-! # Proper cofactor sections on the original differential-polynomial input -/
set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace ProximityGap.ExtendedGradeBudget
open MvPolynomial PolynomialDifferential GradedQuotient SectionHilbert
open FocusedGradeBudget (jets primeJets properJets exactJetsWeight)

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra (Polynomial F) K]

/-- The two equations are algebraic over the coefficient field.
The local parameters vanish at every target and the value coordinate
specializes to the message viewed in the coefficient field. -/
inductive SmoothChart (H G : DifferentialPolynomial F 4) (family : Finset (Polynomial F))
    (k : ℕ) : Prop where
  | mk
      (A : Type)
      [ringA : CommRing A]
      [algA : Algebra K A]
      (φ : MvPolynomial (Fin 5) K →ₐ[K] A)
      (hh : φ (jets (algebraMap (Polynomial F) K) H) = 0)
      (hg : φ (jets (algebraMap (Polynomial F) K) G) = 0)
      (t : A)
      (S : A)
      (u : A)
      (regular : Function.Injective (fun a : A => S*a))
      (den : S ∈ levels φ (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree orderWt H+1) 1)
      (num : t*S ∈ levels φ (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree orderWt H+1) 2)
      (valCost : u ∈ levels φ (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree orderWt H+1) 1)
      (g : Fin 3 → A)
      (cost : ∀ j, g j ∈ graph (levels φ (weightedTotalDegree jetDegreeWeight H) (weightedTotalDegree orderWt H+1)) t k)
      (B : ↥family → Type)
      [ringB : ∀ i, CommRing (B i)]
      [algB : ∀ i, Algebra K (B i)]
      [baseB : ∀ i, Algebra (MvPolynomial (Fin 3) K) (B i)]
      [tower : ∀ i, IsScalarTower K (MvPolynomial (Fin 3) K) (B i)]
      [smooth : ∀ i, Algebra.FormallySmooth (MvPolynomial (Fin 3) K) (B i)]
      (res : ∀ i, A →ₐ[K] B i)
      (ev : ∀ i, B i →ₐ[K] K)
      (coord : ∀ i j, res i (g j) = algebraMap (MvPolynomial (Fin 3) K) (B i) (MvPolynomial.X j))
      (vanish : ∀ i j, ev i (res i (g j)) = 0)
      (value : ∀ i, ev i (res i u) = algebraMap (Polynomial F) K i.val)

variable [IsFractionRing (Polynomial F) K]

/-- Provide the proper-section input of factorBudget using only algebraic
conditions on each chart, with no population or Hilbert hypothesis. -/
theorem sectionOfSmoothCharts {H : DifferentialPolynomial F 4}
    {family : Finset (Polynomial F)} {c : Cut}
    (hp : Prime H) (hq : 0 < weightedTotalDegree lastWt H)
    (hr : (weightedTotalDegree lastWt H, weightedTotalDegree orderWt H,
      weightedTotalDegree jetDegreeWeight H) ∈ LadderCeiling.cases)
    (hc : c ∈ tests) (ha : Applies H c)
    (charts : ∀ G : DifferentialPolynomial F 4, ¬ H ∣ G →
      weightedTotalDegree jetDegreeWeight G ≤ c.spec.v →
      weightedTotalDegree orderWt G ≤ c.spec.W →
      (∀ f ∈ family, differentialSpecialization G f = 0) → SmoothChart K H G family depth) :
    SectionBound H family c := by
  intro G hn hd hw hv
  obtain @⟨A,rA,aA,φ,hh,hg,t,S,u,reg,den,num,valCost,g,cost,B,rB,aB,bB,tw,sm,
    res,ev,coord,vanish,value⟩ := charts G hn hd hw hv
  have jet (P : DifferentialPolynomial F 4) :
      deg (jets (algebraMap (Polynomial F) K) P) = weightedTotalDegree jetDegreeWeight P := by
    unfold deg
    rw [exactJetsWeight]
    have e : (fun v : Option (Fin 5) => v.elim 0 (fun _ => (1:ℕ))) =
        jetDegreeWeight (d := 4) := by
      funext i
      cases i <;> rfl
    rw [e]
  have ord (P : DifferentialPolynomial F 4) :
      weightedTotalDegree (fun j => j.val) (jets (algebraMap (Polynomial F) K) P) =
      weightedTotalDegree orderWt P := by
    rw [exactJetsWeight]
    have e : (fun v : Option (Fin 5) => v.elim 0 (fun j => j.val)) = orderWt := by
      funext i
      cases i <;> rfl
    rw [e]
  have inj : Function.Injective (fun i => ev i (res i u)) := by
    intro i j he
    apply Subtype.ext
    apply IsFractionRing.injective (Polynomial F) K
    exact (value i).symm.trans (he.trans (value j))
  rw [← Fintype.card_coe]
  exact smoothPopulation (primeJets (K := K) hp hq) (properJets hp hq hn) φ hh hg hc hr ha
    (jet H) (ord H) ((jet G).trans_le hd) ((ord G).trans_le hw)
    t S u reg den num valCost g cost B res ev coord vanish inj

#print axioms sectionOfSmoothCharts
end ProximityGap.ExtendedGradeBudget
