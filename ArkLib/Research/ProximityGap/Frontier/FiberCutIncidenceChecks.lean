/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.RationalFiberIncidence
import ArkLib.Research.ProximityGap.Frontier.WeightedFiberPricing
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Boundary clients of incidence through finite maps -/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.FiberCutIncidenceChecks
open MvPolynomial WeightedPinnedTaylor ShiftedPowerLift LocalIncidence
variable {F : Type*} [Field F]

/-- The old multiplicity guard fails by a factor of three million, while every
coordinate degree is below the unchanged price. -/
theorem guard_unnecessary_fixture :
    (∏ i : Fin 4, weight 100 100 i) = 2400000000 ∧
    rate 8 4 4 (cost 3 100 100 1 3) = 800 ∧
    ∀ i : Fin 4, (weight 100 100 i : ℚ) ≤ rate 8 4 4 (cost 3 100 100 1 3) := by
  refine ⟨by norm_num [weight, Fin.prod_univ_succ], by norm_num [rate, cost, loss], ?_⟩
  exact weight_le_rate (by decide) (by decide) (by decide)

/-- The normalized geometric price is exactly invariant under this scaling. -/
theorem scaling_fixture : affinePrice 3 100 100 1 3 8 4 4 =
    affinePrice 3 1 1 1 3 8 4 4 := by
  simpa using affinePrice_scale (r := 3) (u := 1) (b := 1) (ν := 1)
    (W := 3) (n := 8) (A := 4) (k := 4) 100 (by decide)

/-- The two-coordinate fibre is finite in every characteristic, even at branches. -/
theorem weights_two_three_finite (γ y : Fin 2 → F) :
    {x : Fin 2 → F | ∀ i, aeval x (X i ^ (![2, 3] i) + C (γ i)) = y i}.Finite :=
  coordinate_fiber_finite ![2, 3] (by intro i; fin_cases i <;> norm_num) γ y

/-- The geometric bound works without separability, including characteristic three. -/
theorem weights_two_three_bound [IsAlgClosed F] (γ y : Fin 2 → F)
    (S : Finset (Fin 2 → F)) (hS : ∀ x ∈ S, powerMap ![2, 3] γ x = y) :
    (S.card : ℚ) ≤ 9 := by
  have h := card_fiber_le (P := ⊥)
    (fun i : Fin 2 => X i ^ (![2, 3] i) + C (γ i)) y (R := 3) (by norm_num)
    (by
      intro i
      apply (Nat.cast_le.mpr (coordinate_degree_le ![2, 3] γ i)).trans
      fin_cases i <;> norm_num)
    (weights_two_three_finite γ y) S (by intro x hx; simp) (by
      intro x hx i
      have he := congrFun (hS x hx) i
      simpa [powerMap] using he)
  norm_num [affineDegree_bot, natDegree_affineHilbertPolynomial_bot,
    Nat.card_eq_fintype_card] at h
  exact_mod_cast h

/-- Zero coordinates require no positive weight: the affine space is a singleton. -/
theorem no_variables_finite (γ y : Fin 0 → F) :
    {x : Fin 0 → F | ∀ i, aeval x (X i ^ (0 : ℕ) + C (γ i)) = y i}.Finite :=
  coordinate_fiber_finite (fun _ : Fin 0 => 0) (fun i => Fin.elim0 i) γ y

/-- The projective coordinate permutation [1:x:z] ↦ [x:1:z] on x ≠ 0
has singleton affine-chart fibres. The excluded denominator is essential. -/
theorem projective_chart_finite (y : Fin 2 → F) :
    {x : Fin 2 → F | aeval x (X 0 : MvPolynomial (Fin 2) F) ≠ 0 ∧ ∀ i,
      aeval x (![1, X 1] i : MvPolynomial (Fin 2) F) =
        y i * aeval x (X 0 : MvPolynomial (Fin 2) F)}.Finite := by
  apply Set.Subsingleton.finite
  intro x hx z hz
  have hx0 : (1 : F) = y 0 * x 0 := by simpa using hx.2 0
  have hz0 : (1 : F) = y 0 * z 0 := by simpa using hz.2 0
  have hy0 : y 0 ≠ 0 := by
    intro he
    simp [he] at hx0
  have h0 : x 0 = z 0 := mul_left_cancel₀ hy0 (hx0.symm.trans hz0)
  have hx1 : x 1 = y 1 * x 0 := by simpa using hx.2 1
  have hz1 : z 1 = y 1 * z 0 := by simpa using hz.2 1
  ext i
  fin_cases i
  · exact h0
  · change x 1 = z 1
    rw [hx1, hz1, h0]

/-- The rational-chart fibre estimate introduces no degree factor for its denominator. -/
theorem projective_chart_bound [IsAlgClosed F] (y : Fin 2 → F)
    (S : Finset (Fin 2 → F)) (hS : ∀ x ∈ S, aeval x (X 0 : MvPolynomial (Fin 2) F) ≠ 0)
    (hy : ∀ x ∈ S, ∀ i,
      aeval x (![1, X 1] i : MvPolynomial (Fin 2) F) =
        y i * aeval x (X 0 : MvPolynomial (Fin 2) F)) :
    (S.card : ℚ) ≤ 1 := by
  have h := card_rational_fiber_le (P := ⊥) ![1, X 1] (X 0) y (R := 1)
    (by norm_num) (by intro i; fin_cases i <;> simp) (by simp)
    (projective_chart_finite y) S (fun x hx => ⟨by simp, hS x hx⟩) hy
  simpa [affineDegree_bot] using h

#print axioms guard_unnecessary_fixture
#print axioms scaling_fixture
#print axioms weights_two_three_finite
#print axioms weights_two_three_bound
#print axioms no_variables_finite
#print axioms projective_chart_finite
#print axioms projective_chart_bound
end ProximityGap.FiberCutIncidenceChecks
