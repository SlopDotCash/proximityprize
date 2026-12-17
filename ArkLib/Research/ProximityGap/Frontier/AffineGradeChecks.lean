/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.AffineGradeCount
import Mathlib.Tactic.NormNum

/-! # Boundary and tapered-support clients for the affine-grade count -/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.AffineGradeChecks
open MvPolynomial PolynomialDifferential Finset WeightedPinnedTaylor

/-- The largest jet degree and the largest index occur in different monomials. -/
def tapered : DifferentialPolynomial ℚ 3 := X (some 0) ^ 8 + X (some 3) ^ 2

private theorem tapered_support : tapered.support =
    {Finsupp.single (some 0) 8, Finsupp.single (some 3) 2} := by
  classical
  have hne : Finsupp.single (some (0 : Fin 4)) 8 ≠ Finsupp.single (some (3 : Fin 4)) 2 := by
    intro h
    have := congrArg (fun m : JetVariable 3 →₀ ℕ => m (some 0)) h
    norm_num at this
  change ((X (some 0) : DifferentialPolynomial ℚ 3) ^ 8 + X (some 3) ^ 2).support = _
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
  change ((Finsupp.single _ (1 : ℚ)) + Finsupp.single _ 1).support = _
  rw [Finsupp.support_add_eq]
  · simp
  · simp [hne]

/-- The true grade is 8; adding the two separate maxima gives 14. -/
theorem tapered_grades : tapered.weightedTotalDegree (jetWeight 1 1) = 8 ∧
    jetTotalDegree tapered = 8 ∧ tapered.weightedTotalDegree (indexWeight 4) = 6 := by
  simp only [jetTotalDegree, weightedTotalDegree, tapered_support,
    Finset.sup_insert, Finset.sup_singleton, Finsupp.weight_single, smul_eq_mul]
  norm_num [jetWeight, jetDegreeWeight, indexWeight]

/-- The new unit price is 9 instead of 21 at this exact support. -/
theorem tapered_cost : AffineGradeTaylor.loss 3 1 1 8 = 4 ∧
    AffineGradeTaylor.cost 3 1 1 8 = 9 ∧
    WeightedPinnedTaylor.cost 3 1 1 8 6 = 21 := by
  norm_num [AffineGradeTaylor.loss, AffineGradeTaylor.cost,
    WeightedPinnedTaylor.loss, WeightedPinnedTaylor.cost]

/-- Direct use of the new numerator estimate on the tapered equation. -/
theorem tapered_numerator (ξ : ℚ) (l : ℕ) :
    (rationalTaylorNumerator ξ tapered l).weightedTotalDegree (weight 1 1) ≤
      (2 * (l - 3) - 1) * 4 + (1 + l) := by
  simpa [AffineGradeTaylor.loss] using AffineGradeTaylor.numerator ξ tapered tapered_grades.1.le l

/-- The exact regular-price ratio is 27/343 at every grid and agreement count. -/
theorem tapered_price_ratio (n A k : ℕ) :
    AffineGradeTaylor.price 3 n A k 1 1 8 =
      (27 / 343 : ℚ) *
      WeightedPinnedTaylor.price 3 n A k 1 1 8 6 := by
  norm_num [AffineGradeTaylor.price, AffineGradeTaylor.cost, AffineGradeTaylor.loss,
    WeightedPinnedTaylor.price,
    WeightedPinnedTaylor.cost, WeightedPinnedTaylor.loss, rate]
  ring

/-- The original rectangular cap is an exact specialization of the new costs. -/
theorem rectangular_cost (r u b ν W : ℕ) :
    AffineGradeTaylor.cost r u b (u * ν + b * W) = WeightedPinnedTaylor.cost r u b ν W := rfl

/-- Zero loss and zero slope are retained by truncated subtraction. -/
theorem boundary_costs : AffineGradeTaylor.loss 3 1 1 2 = 0 ∧ AffineGradeTaylor.cost 3 1 1 2 = 1 ∧
    AffineGradeTaylor.loss 3 2 0 8 = 6 ∧ AffineGradeTaylor.cost 3 2 0 8 = 12 ∧
    AffineGradeTaylor.loss 0 1 1 1 = 0 ∧ AffineGradeTaylor.cost 0 1 1 1 = 1 := by
  norm_num [AffineGradeTaylor.loss, AffineGradeTaylor.cost]

/-- Adding independent-variable terms realizes the same tapered support on
an actual regular polynomial trajectory. -/
def taperedTrajectory : DifferentialPolynomial ℚ 3 := tapered - X none ^ 24 - 1

theorem taperedTrajectory_cap :
    taperedTrajectory.weightedTotalDegree (jetWeight 1 1) ≤ 8 := by
  apply mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mp
  have ht := mem_restrictWeightedDegree_iff_weightedTotalDegree_le.mpr tapered_grades.1.le
  have hx : (X none ^ 24 : DifferentialPolynomial ℚ 3) ∈
      restrictWeightedDegree (jetWeight 1 1) 8 := by
    rw [MvPolynomial.X_pow_eq_monomial, monomial_mem_restrictWeightedDegree]
    norm_num [Finsupp.weight_single, jetWeight, jetDegreeWeight, indexWeight]
  change tapered - X none ^ 24 - 1 ∈ restrictWeightedDegree (jetWeight 1 1) 8
  exact (restrictWeightedDegree (R := ℚ) (jetWeight (r := 3) 1 1) 8).sub_mem
    ((restrictWeightedDegree (R := ℚ) (jetWeight (r := 3) 1 1) 8).sub_mem ht hx)
    (by simpa only [MvPolynomial.C_1] using
      C_mem_restrictWeightedDegree (jetWeight (r := 3) 1 1) 8 (1 : ℚ))

/-- X³ solves the tapered equation and its top separant specializes to 2. -/
theorem taperedTrajectory_regular :
    differentialSpecialization taperedTrajectory (Polynomial.X ^ 3) = 0 ∧
    differentialSpecialization (separant taperedTrajectory (Fin.last 3))
      (Polynomial.X ^ 3) = 2 := by
  have hthird : Polynomial.hasseDeriv 3 (Polynomial.X ^ 3 : Polynomial ℚ) = 1 := by
    rw [show (Polynomial.X ^ 3 : Polynomial ℚ) = Polynomial.monomial 3 1 by
        simpa only [Polynomial.C_1, one_mul] using
          (Polynomial.C_mul_X_pow_eq_monomial (a := (1 : ℚ)) (n := 3)),
      Polynomial.hasseDeriv_monomial]
    norm_num
  constructor
  · simp [taperedTrajectory, tapered, differentialSpecialization,
      differentialSpecializationHom, hthird, ← pow_mul]
  · simp [taperedTrajectory, tapered, separant, differentialSpecialization,
      differentialSpecializationHom, hthird]

/-- The primary API recovers the old regular theorem with exactly the old
argument order once the rectangular support cap is supplied. -/
theorem rectangular_regular {F : Type*} [Field F] {r k n A ν W u b : ℕ}
    (Q : DifferentialPolynomial F r) (hd : jetTotalDegree Q ≤ ν)
    (hw : Q.weightedTotalDegree (indexWeight (r + 1)) ≤ W)
    (hu : 0 < u) (hcost : u ≤ b + WeightedPinnedTaylor.loss r u b ν W)
    (hchar : ∀ i : Fin (r + 1), (weight u b i : F) ≠ 0)
    (hM : (multiplicity r u b : ℚ) ≤ rate n A k (WeightedPinnedTaylor.cost r u b ν W))
    (dom : Fin n ↪ F) (y : Fin n → F)
    (hk : 0 < k) (hkA : k ≤ A) (hAn : A ≤ n)
    (hbin : ∀ i, r < i → i < k → (i.choose r : F) ≠ 0)
    (S : Finset (Polynomial F))
    (hsep : ∀ P ∈ S, differentialSpecialization (separant Q (Fin.last r)) P ≠ 0)
    (hS : ∀ P ∈ S, P ∈ ReedSolomon.HiddenDerivative.directJetAgreementSolutions Q dom y k A) :
    (S.card : ℚ) ≤ (↑(Q.weightedTotalDegree (jetWeight u b)) : ℚ) *
      WeightedPinnedTaylor.price r n A k u b ν W := by
  exact AffineGradeTaylor.regular Q (WeightedPinnedTaylor.degree Q hd hw u b)
    hu hcost hchar hM dom y hk hkA hAn hbin S hsep hS

#print axioms tapered_grades
#print axioms tapered_cost
#print axioms tapered_numerator
#print axioms tapered_price_ratio
#print axioms rectangular_cost
#print axioms boundary_costs
#print axioms taperedTrajectory_cap
#print axioms taperedTrajectory_regular
#print axioms rectangular_regular
end ProximityGap.AffineGradeChecks
