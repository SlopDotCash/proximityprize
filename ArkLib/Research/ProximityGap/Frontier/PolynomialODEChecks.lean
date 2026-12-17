/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.PolynomialODECount
import ArkLib.Research.ProximityGap.Frontier.AffineGradeCount
import Mathlib.Data.ZMod.Basic

/-! # Nonlinear clients and boundary controls for the polynomial-flow count -/
set_option autoImplicit false
namespace ProximityGap.PolynomialODEChecks
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor PolynomialODE
noncomputable section
variable {F : Type*} [Field F]

/-- Two nonconstant messages solve this nonlinear explicit second-order ODE. -/
def rhs : MvPolynomial (Option (Fin 2)) F := X (some 0) ^ 2 - X none ^ 2

theorem rhs_grade : (rhs (F := F)).weightedTotalDegree
    (fun o : Option (Fin 2) => o.elim 0 (weight 1 0)) ≤ 2 := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sub_mem
  · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
    simp [Finsupp.weight_single, weight]
  · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
    simp [Finsupp.weight_single]

theorem positive_solution : Solves (rhs (F := F)) Polynomial.X := by
  simp [Solves, rhs, PolynomialFlow.state, jets, Function.iterate_succ_apply']

theorem negative_solution : Solves (rhs (F := F)) (-Polynomial.X) := by
  simp [Solves, rhs, PolynomialFlow.state, jets, Function.iterate_succ_apply']

theorem distinct_messages : (Polynomial.X : Polynomial ℚ) ≠ -Polynomial.X := by
  intro he
  have h := congrArg (fun p : Polynomial ℚ => p.coeff 1) he
  norm_num at h

/-- Direct operational count for the two-state nonlinear system over every field. -/
theorem nonlinear_count {n A k : ℕ} (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 2 ≤ k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hchar : ∀ j < k, (j.factorial : F) ≠ 0)
    (S : Finset (Polynomial F)) (hdeg : ∀ P ∈ S, P.degree < k)
    (hsol : ∀ P ∈ S, Solves rhs P)
    (hA : ∀ P ∈ S, A ≤ {j | P.eval (dom j) = y j}.ncard) :
    (S.card : ℚ) ≤ rate n A k 1 ^ 2 := by
  have hb := PolynomialODE.count (by decide : 0 < 2) rhs rhs_grade (by decide : 0 < 1)
    (by simp [weight] : ∀ i : Fin 2, (weight 1 0 i : F) ≠ 0)
    hk dom y (by omega) hkA hAn hchar S hdeg hsol hA
  simpa [AffineGradeTaylor.loss, weight] using hb

/-- The equivalent implicit equation uses Hasse second derivatives. -/
def implicitEquation : DifferentialPolynomial ℚ 2 :=
  C 2 * X (some 2) - X (some 0) ^ 2 + X none ^ 2

theorem implicit_grade : implicitEquation.weightedTotalDegree (jetWeight 1 0) = 2 := by
  classical
  apply le_antisymm
  · apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply Submodule.add_mem
    · apply Submodule.sub_mem
      · rw [← MvPolynomial.smul_eq_C_mul]
        apply Submodule.smul_mem
        apply X_mem_restrictWeightedDegree
        norm_num [jetWeight, jetDegreeWeight, indexWeight]
      · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
        norm_num [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
    · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
      norm_num [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
  · have hm : (Finsupp.single (some (0 : Fin 3)) 2) ∈ implicitEquation.support := by
      apply mem_support_iff.mpr
      norm_num [implicitEquation, map_add, coeff_sub, coeff_C_mul, coeff_X, coeff_X_pow,
        Finsupp.single_eq_single_iff]
    simpa [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight] using
      le_weightedTotalDegree (jetWeight 1 0) hm

/-- The old implicit regular price has the additional initial grade factor two
and cost two in both dimensions. The structured bound is exactly one eighth. -/
theorem price_ratio (n A k : ℕ) :
    rate n A k 1 ^ 2 = (1 / 8 : ℚ) * (2 * AffineGradeTaylor.price 2 n A k 1 0 2) := by
  norm_num [AffineGradeTaylor.price, AffineGradeTaylor.cost, AffineGradeTaylor.loss,
    WeightedPinnedTaylor.multiplicity, weight, rate]
  ring

/-- A linear/forcing equation can have zero excess grade. The unit cost
remains positive through the initial-coordinate weight. -/
theorem zero_loss_cost :
    max 3 (0 + AffineGradeTaylor.loss 4 3 0 0) = 3 ∧
    max 1 (2 + AffineGradeTaylor.loss 4 1 2 9) = 2 := by
  norm_num [AffineGradeTaylor.loss]

/-- In characteristic five, dropping the factorial guard destroys uniqueness
of a degree-below-six trajectory from its initial state. -/
theorem small_characteristic_failure :
    (Polynomial.X ^ 5 : Polynomial (ZMod 5)).derivative = 0 ∧
    (Polynomial.X ^ 5 : Polynomial (ZMod 5)).eval 0 = 0 ∧
    (Polynomial.X ^ 5 : Polynomial (ZMod 5)) ≠ 0 ∧
    (Polynomial.X ^ 5 : Polynomial (ZMod 5)).degree < 6 ∧
    ((5).factorial : ZMod 5) = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  refine ⟨?_, by simp, pow_ne_zero _ Polynomial.X_ne_zero, ?_, ?_⟩
  · have hc : Polynomial.C ((5 : ℕ) : ZMod 5) = 0 := by
      rw [ZMod.natCast_self, Polynomial.C_0]
    rw [Polynomial.derivative_X_pow, hc, zero_mul]
  · rw [Polynomial.degree_X_pow]
    norm_num
  · change (120 : ZMod 5) = 0
    calc
      (120 : ZMod 5) = 24 * 5 := by norm_num
      _ = 0 := by rw [h5, mul_zero]

#print axioms rhs_grade
#print axioms positive_solution
#print axioms negative_solution
#print axioms distinct_messages
#print axioms nonlinear_count
#print axioms implicit_grade
#print axioms price_ratio
#print axioms zero_loss_cost
#print axioms small_characteristic_failure
end
end ProximityGap.PolynomialODEChecks
