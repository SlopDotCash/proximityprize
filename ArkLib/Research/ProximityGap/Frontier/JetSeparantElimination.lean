/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Data.Polynomial.Differential.DerivativeDescent
import ArkLib.Data.Polynomial.FractionFieldResultant
import ArkLib.Data.Polynomial.ResultantSpecialization
import ArkLib.ToMathlib.MvPolynomial.OptionWeightedDegree
import ArkLib.ToMathlib.MvPolynomial.RootContraction

/-! # Eliminating a singular highest jet

An irreducible equation with nonzero highest separant has a nonzero
lower-order resultant. Every singular polynomial solution satisfies that
resultant. The coordinate argument generalizes the order-zero construction
in `PolynomialDifferential.RootPresentation`; no counting bound is assumed.
-/
set_option autoImplicit false
namespace ProximityGap.JetSeparantElimination
open PolynomialDifferential MvPolynomial
open scoped Polynomial
noncomputable section
variable {F : Type*} [CommRing F] {r : ℕ}

/-- Move the highest jet to the distinguished outer polynomial variable. -/
def varEquiv (r : ℕ) : JetVariable (r + 1) ≃ Option (JetVariable r) :=
  (Equiv.optionCongr (finSuccEquivLast (n := r + 1))).trans
    (Equiv.swap none (some none))

@[simp] theorem varEquiv_none : varEquiv r none = some none := by
  simp [varEquiv]
@[simp] theorem varEquiv_last : varEquiv r (some (Fin.last (r + 1))) = none := by
  simp [varEquiv, finSuccEquivLast_last]
@[simp] theorem varEquiv_castSucc (i : Fin (r + 1)) :
    varEquiv r (some i.castSucc) = some (some i) := by
  simp [varEquiv, finSuccEquivLast_castSucc, Equiv.swap_apply_of_ne_of_ne]

/-- A ring equivalence, with the lower jets as coefficients. -/
def presentation (r : ℕ) : DifferentialPolynomial F (r + 1) ≃ₐ[F]
    Polynomial (DifferentialPolynomial F r) :=
  (renameEquiv F (varEquiv r)).trans (optionEquivLeft F (JetVariable r))

@[simp] theorem presentation_C (c : F) :
    presentation r (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [presentation]
@[simp] theorem presentation_X_none :
    presentation r (MvPolynomial.X none : DifferentialPolynomial F (r + 1)) =
      Polynomial.C (MvPolynomial.X none) := by
  simp [presentation]
@[simp] theorem presentation_X_last :
    presentation r (MvPolynomial.X (some (Fin.last (r + 1))) : DifferentialPolynomial F (r + 1)) =
      Polynomial.X := by
  simp [presentation]
@[simp] theorem presentation_X_castSucc (i : Fin (r + 1)) :
    presentation r (MvPolynomial.X (some i.castSucc) : DifferentialPolynomial F (r + 1)) =
      Polynomial.C (MvPolynomial.X (some i)) := by
  simp [presentation]

@[simp] theorem presentation_degree (Q : DifferentialPolynomial F (r + 1)) :
    (presentation r Q).natDegree = jetDegree Q (Fin.last (r + 1)) := by
  rw [presentation, AlgEquiv.trans_apply, natDegree_optionEquivLeft, renameEquiv_apply]
  have h := degreeOf_rename_of_injective (p := Q) (varEquiv r).injective
    (some (Fin.last (r + 1)))
  rw [varEquiv_last] at h
  exact h

@[simp] theorem presentation_derivative (Q : DifferentialPolynomial F (r + 1)) :
    presentation r (separant Q (Fin.last (r + 1))) = (presentation r Q).derivative := by
  unfold presentation separant
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, renameEquiv_apply, renameEquiv_apply,
    ← pderiv_rename (varEquiv r).injective, varEquiv_last]
  exact optionEquivLeft_pderiv_none _

/-- Each coefficient loses the highest-jet exponent from its total jet budget.
The independent variable retains weight zero. -/
theorem coefficient_degree (Q : DifferentialPolynomial F (r + 1)) (j : ℕ) :
    jetTotalDegree ((presentation r Q).coeff j) ≤ jetTotalDegree Q - j := by
  classical
  let w : Option (JetVariable r) → ℕ := fun v => v.elim 1 jetDegreeWeight
  have hr : (rename (varEquiv r) Q).weightedTotalDegree w ≤ jetTotalDegree Q := by
    rw [rename_eq_aeval]
    apply weightedTotalDegree_aeval_le_of_le jetDegreeWeight w _ Q
    intro v
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply X_mem_restrictWeightedDegree
    cases v with
    | none => simp [w, jetDegreeWeight]
    | some i =>
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [w, jetDegreeWeight]
      · simp [w, jetDegreeWeight]
  unfold jetTotalDegree weightedTotalDegree
  apply Finset.sup_le
  intro u hu
  change u ∈ ((optionEquivLeft F (JetVariable r) (rename (varEquiv r) Q)).coeff j).support at hu
  have h := (le_weightedTotalDegree w ((mem_support_coeff_optionEquivLeft F).mp hu)).trans hr
  rw [show w = (fun v => v.elim 1 jetDegreeWeight) from rfl, Finsupp.weight_optionElim] at h
  change (Finsupp.weight jetDegreeWeight) u ≤ jetTotalDegree Q - j
  simp only [one_mul] at h
  omega

/-- Evaluation after separating the highest variable agrees with Hasse specialization. -/
theorem presentation_eval (Q : DifferentialPolynomial F (r + 1)) (P : F[X]) :
    ((presentation r Q).map (differentialSpecializationHom P).toRingHom).eval
      (Polynomial.hasseDeriv (r + 1) P) = differentialSpecialization Q P := by
  change _ = differentialSpecializationHom P Q
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add Q S hQ hS =>
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hQ, hS]
  | mul_X Q j hQ =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hQ, map_mul]
    apply congrArg (fun z : F[X] => differentialSpecializationHom P Q * z)
    cases j with
    | none => simp
    | some i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp

/-- The padded derivative resultant, now an equation in one fewer jet. -/
def lower (Q : DifferentialPolynomial F (r + 1)) : DifferentialPolynomial F r :=
  Polynomial.resultant (presentation r Q) (presentation r Q).derivative
    (jetDegree Q (Fin.last (r + 1))) (jetDegree Q (Fin.last (r + 1)) - 1)

/-- Singularity along an entire polynomial solution forces the lower-order equation.
No characteristic or irreducibility hypothesis is needed for this implication. -/
theorem singular_solution (Q : DifferentialPolynomial F (r + 1))
    (hpos : 0 < jetDegree Q (Fin.last (r + 1))) (P : F[X])
    (hQ : differentialSpecialization Q P = 0)
    (hs : differentialSpecialization (separant Q (Fin.last (r + 1))) P = 0) :
    differentialSpecialization (lower Q) P = 0 := by
  apply Polynomial.map_resultant_eq_zero_of_common_root
    (differentialSpecializationHom P).toRingHom (presentation r Q)
    (presentation r Q).derivative (by rw [presentation_degree])
    ((Polynomial.natDegree_derivative_le _).trans (by rw [presentation_degree]))
    (Or.inl hpos.ne') (Polynomial.hasseDeriv (r + 1) P)
  · rwa [presentation_eval]
  · rw [← presentation_derivative, presentation_eval]
    exact hs

section Field
variable {K : Type*} [Field K]

/-- Nonvanishing follows from irreducibility and a nonzero separant, including in
positive characteristic when the separant's degree drops. -/
theorem lower_ne_zero {Q : DifferentialPolynomial K (r + 1)} (hQ : Irreducible Q)
    (hs : separant Q (Fin.last (r + 1)) ≠ 0) : lower Q ≠ 0 := by
  have hi : Irreducible (presentation r Q) := hQ.map (presentation r)
  have hd : (presentation r Q).derivative ≠ 0 := by
    rw [← presentation_derivative]
    exact (presentation r).injective.ne (by simpa using hs)
  have h := Polynomial.resultant_derivative_ne_zero_of_irreducible (presentation r Q) hi hd
  simpa only [presentation_degree, lower] using h

/-- A characteristic-explicit form: the highest degree must be nonzero in the field. -/
theorem lower_ne_zero_of_degree {Q : DifferentialPolynomial K (r + 1)} (hQ : Irreducible Q)
    (hc : (jetDegree Q (Fin.last (r + 1)) : K) ≠ 0) : lower Q ≠ 0 :=
  lower_ne_zero hQ (separant_ne_zero Q _ hc)

/-- Every solution is either regular for the original equation or solves the nonzero
lower-order equation. This splits solutions; it does not assert a list-size bound. -/
theorem solution_split {Q : DifferentialPolynomial K (r + 1)} (hQ : Irreducible Q)
    (hc : (jetDegree Q (Fin.last (r + 1)) : K) ≠ 0) (P : K[X])
    (hP : differentialSpecialization Q P = 0) :
    lower Q ≠ 0 ∧
    (differentialSpecialization (separant Q (Fin.last (r + 1))) P ≠ 0 ∨
      differentialSpecialization (lower Q) P = 0) := by
  refine ⟨lower_ne_zero_of_degree hQ hc, ?_⟩
  by_cases hs : differentialSpecialization (separant Q (Fin.last (r + 1))) P = 0
  · right
    apply singular_solution Q _ P hP hs
    by_contra hn
    have hz : jetDegree Q (Fin.last (r + 1)) = 0 := by omega
    exact hc (by rw [hz]; simp)
  · exact Or.inl hs
end Field

#print axioms coefficient_degree
#print axioms presentation_eval
#print axioms singular_solution
#print axioms lower_ne_zero
#print axioms solution_split
end
end ProximityGap.JetSeparantElimination
