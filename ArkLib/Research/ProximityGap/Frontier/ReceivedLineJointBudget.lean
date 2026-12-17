/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TwoSurfaceFactorAccounting
import ArkLib.Research.ProximityGap.Frontier.ReceivedLineNewtonLoss

/-! # Simultaneous factor budgets without a square-free primary

The same distinct common factors share value degree, companion plane degree,
coordinate weight, and received-line defect. Defect is additive before any
truncation; its nonnegativity prices all omitted copies and content factors.
This resource theorem is separate from the numerical quarter-rate consumer.
-/
set_option autoImplicit false
noncomputable section
namespace ArkLib.ProximityGap.Frontier.ReceivedLineJointBudget
open Polynomial Finset
open PrimeHDQuadraticDiscriminant ReceivedLineNewtonLoss
open SecondPrimeCoordinateWeight TwoSurfaceFactorAccounting
variable {K I : Type} [Field K] [Fintype I]

/-- The original-coordinate received-line defect, in integers. -/
def defect (d : ℕ) (F : K[X][X][X]) (dom : I ↪ K) (u v : I → K) : ℤ :=
  weightedLoss d (F.map Bivariate.swap.toRingHom)
    (fun i => C (dom i)) (fun i => C (u i) + Polynomial.X * C (v i))

lemma defect_mul (d : ℕ) (F G : K[X][X][X]) (hF : F ≠ 0) (hG : G ≠ 0)
    (dom : I ↪ K) (u v : I → K) :
    defect d (F * G) dom u v = defect d F dom u v + defect d G dom u v := by
  unfold defect
  rw [Polynomial.map_mul]
  exact weightedLoss_mul _ _ _
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hF)
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hG) _ _

lemma defect_one (d : ℕ) (dom : I ↪ K) (u v : I → K) :
    defect d 1 dom u v = 0 := by
  classical
  simp only [defect, weightedLoss, RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom,
    Polynomial.map_one, natDegree_one, CharP.cast_eq_zero, mul_zero, coordinateWeight,
    Bivariate.degreeX, map_pow, one_comp, zero_add, order, diagonal, shiftBi, X_mul_C, map_add,
    map_mul, map_one, natTrailingDegree_one, sum_const_zero, sub_zero, Int.natCast_eq_zero,
    Finset.sup_eq_zero, mem_support_iff, ne_eq]
  intro i hi
  change ((1 : K[X][X][X]).coeff i).natDegree = 0
  by_cases h : i = 0 <;> simp [Polynomial.coeff_one, h]

lemma defect_prod (d : ℕ) (S : Finset K[X][X][X])
    (hS : ∀ f ∈ S, f ≠ 0) (dom : I ↪ K) (u v : I → K) :
    defect d (∏ f ∈ S, f) dom u v = ∑ f ∈ S, defect d f dom u v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [defect_one]
  | @insert f S hf ih =>
    have hSne : (∏ g ∈ S, g) ≠ 0 := (Finset.prod_ne_zero_iff (f := fun g : K[X][X][X] => g)).mpr
      (fun g hg => hS g (Finset.mem_insert_of_mem hg))
    rw [Finset.prod_insert hf, defect_mul d f _ (hS f (Finset.mem_insert_self _ _)) hSne,
      ih (fun g hg => hS g (Finset.mem_insert_of_mem hg)), Finset.sum_insert hf]

lemma defect_le_of_dvd (d : ℕ) (F Q : K[X][X][X]) (hQ : Q ≠ 0) (hf : F ∣ Q)
    (dom : I ↪ K) (u v : I → K) : defect d F dom u v ≤ defect d Q dom u v := by
  apply weightedLoss_le_of_dvd _ _ _
    ((Polynomial.map_ne_zero_iff Bivariate.swap.injective).mpr hQ)
    (Polynomial.map_dvd Bivariate.swap.toRingHom hf)
  intro i j hij
  rw [← map_sub]
  exact ((sub_ne_zero.mpr (fun he => hij (dom.injective he))).isUnit).map C

/-- Four budgets for the same common-factor set. Both parents may contain
arbitrarily repeated factors and arbitrary coordinate/scalar content. -/
theorem joint_budget (d : ℕ) (Q₁ Q₂ : K[X][X][X]) (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (S : Finset K[X][X][X]) (hIrr : ∀ f ∈ S, Irreducible f)
    (hDvd₁ : ∀ f ∈ S, f ∣ Q₁) (hDvd₂ : ∀ f ∈ S, f ∣ Q₂)
    (hNon : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ¬ Associated f g)
    (dom : I ↪ K) (u v : I → K) :
    (∑ f ∈ S, f.natDegree) ≤ Q₁.natDegree ∧
    (∑ f ∈ S, Bivariate.totalDegree f) ≤ Bivariate.totalDegree Q₂ ∧
    (∑ f ∈ S, weight d f) ≤ weight d Q₁ ∧
    (∑ f ∈ S, defect d f dom u v) ≤ defect d Q₁ dom u v := by
  have hne : ∀ f ∈ S, f ≠ 0 := fun f hf => (hIrr f hf).ne_zero
  have hdiv₁ := prod_nonassociated_dvd S hIrr hDvd₁ hNon
  have hdiv₂ := prod_nonassociated_dvd S hIrr hDvd₂ hNon
  obtain ⟨hP, hd, hm, hw⟩ := prod_degrees_and_weight S hne d
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hd]
    exact natDegree_le_of_dvd hdiv₁ hQ₁
  · obtain ⟨R, hR⟩ := hdiv₂
    have hRn : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₂)
    rw [hR, Bivariate.totalDegree_mul hP hRn, hm]
    exact Nat.le_add_right _ _
  · obtain ⟨R, hR⟩ := hdiv₁
    have hRn : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hQ₁)
    rw [hR, weight_mul d _ R hP hRn, hw]
    exact Nat.le_add_right _ _
  · rw [← defect_prod d S hne]
    exact defect_le_of_dvd d _ Q₁ hQ₁ hdiv₁ dom u v

#print axioms defect_prod
#print axioms joint_budget
end ArkLib.ProximityGap.Frontier.ReceivedLineJointBudget
