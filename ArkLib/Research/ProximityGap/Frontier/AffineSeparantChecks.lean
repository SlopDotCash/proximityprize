/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.AffineSeparantCount
import ArkLib.Research.ProximityGap.Frontier.AffineGradeCount

/-! # A strict implicit-equation gain from the actual separant grade -/
set_option autoImplicit false
namespace ProximityGap.AffineSeparantChecks
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor
noncomputable section

def equation : DifferentialPolynomial ℚ 3 := X (some 0)^12 + X (some 3)^2 - X none^36 - 1

theorem equation_grade : equation.weightedTotalDegree (jetWeight 1 1) ≤ 12 := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply Submodule.sub_mem
  · apply Submodule.sub_mem
    · apply Submodule.add_mem
      · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
        norm_num [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
      · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
        norm_num [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
    · rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
      norm_num [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
  · simpa only [C_1] using C_mem_restrictWeightedDegree (jetWeight (r := 3) 1 1) 12 (1 : ℚ)

theorem equation_separant : separant equation (Fin.last 3) = C 2 * X (some 3) := by
  norm_num [equation, separant, pderiv_pow, map_ofNat]

theorem separant_grade :
    (separant equation (Fin.last 3)).weightedTotalDegree (jetWeight 1 1) ≤ 4 := by
  rw [equation_separant]
  apply (weightedTotalDegree_mul_le _ _ _).trans
  rw [weightedTotalDegree_C, zero_add]
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  apply X_mem_restrictWeightedDegree
  norm_num [jetWeight, jetDegreeWeight, indexWeight]

theorem costs : AffineGradeTaylor.loss 3 1 1 12 = 8 ∧
    AffineGradeTaylor.cost 3 1 1 12 = 17 ∧ AffineSeparantFlow.cost 3 1 1 12 4 = 13 := by
  norm_num [AffineGradeTaylor.loss, AffineGradeTaylor.cost, AffineSeparantFlow.cost]

/-- The equation has an actual nonconstant regular solution. -/
theorem regular_trajectory : differentialSpecialization equation (Polynomial.X^3) = 0 ∧
    differentialSpecialization (separant equation (Fin.last 3)) (Polynomial.X^3) = 2 := by
  have hthird : Polynomial.hasseDeriv 3 (Polynomial.X^3 : Polynomial ℚ) = 1 := by
    rw [show (Polynomial.X^3 : Polynomial ℚ) = Polynomial.monomial 3 1 by
      simpa only [Polynomial.C_1, one_mul] using
        (Polynomial.C_mul_X_pow_eq_monomial (a := (1 : ℚ)) (n := 3)),
      Polynomial.hasseDeriv_monomial]
    norm_num
  constructor
  · simp [equation, differentialSpecialization, differentialSpecializationHom, hthird, ← pow_mul]
  · rw [equation_separant]
    simp [differentialSpecialization, differentialSpecializationHom, hthird, map_ofNat]

theorem price_ratio (n A k : ℕ) : AffineSeparantFlow.price 3 n A k 1 1 12 4 =
    (2197/4913 : ℚ) * AffineGradeTaylor.price 3 n A k 1 1 12 := by
  norm_num [AffineSeparantFlow.price, AffineSeparantFlow.cost, AffineGradeTaylor.price,
    AffineGradeTaylor.cost, AffineGradeTaylor.loss, rate]
  ring

/-- The new primary API instantiated on the strict-gain support. -/
theorem regular_client {n A k : ℕ} (hk : 3 < k) (dom : Fin n ↪ ℚ) (y : Fin n → ℚ)
    (hkA : k ≤ A) (hAn : A ≤ n) (S : Finset (Polynomial ℚ))
    (hsep : ∀ P ∈ S, differentialSpecialization (separant equation (Fin.last 3)) P ≠ 0)
    (hS : ∀ P ∈ S, P ∈
      ReedSolomon.HiddenDerivative.directJetAgreementSolutions equation dom y k A) :
    (S.card : ℚ) ≤ (↑(equation.weightedTotalDegree (jetWeight 1 1)) : ℚ) *
      AffineSeparantFlow.price 3 n A k 1 1 12 4 := by
  apply AffineSeparantFlow.regular equation equation_grade separant_grade
    (by norm_num [AffineGradeTaylor.loss]) (by decide : 0 < 1) _ hk dom y
    (by omega) hkA hAn _ S hsep hS
  · intro i
    exact_mod_cast (by simp [weight] : weight 1 1 i ≠ 0)
  · intro j _
    exact_mod_cast Nat.factorial_ne_zero j

/-- Equal separant and full-loss budgets recover the old unit price exactly. -/
theorem full_loss_cost (r u b J : ℕ) :
    AffineSeparantFlow.cost r u b J (AffineGradeTaylor.loss r u b J) =
      AffineGradeTaylor.cost r u b J := by
  unfold AffineSeparantFlow.cost AffineGradeTaylor.cost
  congr 1
  omega

/-- The unit price never exceeds the former price under the explicit separant cap. -/
theorem cost_le_old (r u b J s : ℕ) (hs : s ≤ AffineGradeTaylor.loss r u b J) :
    AffineSeparantFlow.cost r u b J s ≤ AffineGradeTaylor.cost r u b J := by
  unfold AffineSeparantFlow.cost AffineGradeTaylor.cost
  omega

/-- Zero loss is usable even when the former u<=b+delta side condition fails. -/
theorem zero_loss_common (ξ : ℚ) {L j : ℕ} (hj : j < L) :
    MvPolynomial.weightedTotalDegree (weight 2 0)
      (AffineSeparantFlow.commonAt ξ (X (some 1) : DifferentialPolynomial ℚ 1) L j) ≤ L * 2 := by
  have hQ : (X (some 1) : DifferentialPolynomial ℚ 1).weightedTotalDegree (jetWeight 2 0) ≤ 2 := by
    apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
    apply X_mem_restrictWeightedDegree
    norm_num [jetWeight, jetDegreeWeight, indexWeight]
  have he : separant (X (some 1) : DifferentialPolynomial ℚ 1) (Fin.last 1) = C 1 := by
    norm_num [separant, pderiv_X, Pi.single_apply]
  have hS : (separant (X (some 1) : DifferentialPolynomial ℚ 1) (Fin.last 1)).weightedTotalDegree
      (jetWeight 2 0) ≤ 0 := by rw [he, weightedTotalDegree_C]
  simpa [AffineSeparantFlow.cost, AffineGradeTaylor.loss] using
    AffineSeparantFlow.commonAt_degree ξ _ hQ hS
      (by norm_num [AffineGradeTaylor.loss] : 0 ≤ AffineGradeTaylor.loss 1 2 0 2) hj

#print axioms equation_grade
#print axioms equation_separant
#print axioms separant_grade
#print axioms costs
#print axioms regular_trajectory
#print axioms price_ratio
#print axioms regular_client
#print axioms full_loss_cost
#print axioms cost_le_old
#print axioms zero_loss_common
end
end ProximityGap.AffineSeparantChecks
