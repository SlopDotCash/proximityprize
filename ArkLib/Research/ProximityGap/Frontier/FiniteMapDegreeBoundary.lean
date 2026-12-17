/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import ArkLib.Research.ProximityGap.Frontier.FiberCutIncidence
import ArkLib.Research.ProximityGap.Frontier.WeightedFiberPricing
import Mathlib.Algebra.BigOperators.Fin

/-! # Sharpness and the degree boundary for finite-map incidence

Equal power maps attain the geometric fibre bound in every dimension.
Without the coordinate-degree condition, even finite maps on the affine
line have arbitrarily large single-image families. The local-tests
hypothesis for subfamilies with two images then holds vacuously. This is
a characteristic-zero family, not an extrapolation from small fields.
-/
set_option autoImplicit false
noncomputable section
namespace ProximityGap.FiniteMapDegreeBoundary
open MvPolynomial ShiftedPowerLift LocalIncidence
variable {F : Type*} [Field F] [IsAlgClosed F]

/-- The `R^d` fibre bound is sharp when the coordinate powers are separable. -/
theorem power_fiber_saturates (d m : ℕ) (hm : 0 < m) (hchar : (m : F) ≠ 0) :
    (fiber (fun _ : Fin d => m) (fun _ => (0 : F)) (fun _ => 1)).card = m ^ d := by
  rw [card_fiber _ (fun _ => hm) (fun _ => hchar) _ _ (fun _ => zero_ne_one)]
  simp

/-- For each proposed degree-free bound, a finite map on the affine line
has a fibre exceeding it. All fibres are finite, not just the selected one. -/
theorem no_uniform_fiber_bound [CharZero F] (B : ℕ) :
    ∃ (f : Fin 1 → MvPolynomial (Fin 1) F) (S : Finset (Fin 1 → F)),
      (∀ y : Fin 1 → F, {x : Fin 1 → F | ∀ i, aeval x (f i) = y i}.Finite) ∧
      (∀ x ∈ S, ∀ i, aeval x (f i) = 1) ∧ B < S.card := by
  let w := fun _ : Fin 1 => B + 1
  let γ := fun _ : Fin 1 => (0 : F)
  let y := fun _ : Fin 1 => (1 : F)
  let S := fiber w γ y
  refine ⟨(fun i => X i ^ w i + C (γ i)), S,
    coordinate_fiber_finite w (fun _ => Nat.succ_pos _) γ, ?_, ?_⟩
  · intro x hx i
    have he := congrFun ((mem_fiber w (fun _ => Nat.succ_pos _) γ y x).mp hx) i
    simpa only [powerMap, map_add, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self_apply] using he
  · have hc : S.card = B + 1 := by
      simpa only [pow_one] using power_fiber_saturates (F := F) 1 (B + 1)
        (Nat.succ_pos _) (by exact_mod_cast (Nat.succ_ne_zero B))
    omega

/-- Dropping the coordinate-degree condition from the incidence theorem is
false even with all incidences present and all other map hypotheses intact. -/
theorem degree_free_incidence_false [CharZero F] (B : ℕ) :
    ∃ (f : Fin 1 → MvPolynomial (Fin 1) F) (S : Finset (Fin 1 → F)),
      (∀ y : Fin 1 → F, {x : Fin 1 → F | ∀ i, aeval x (f i) = y i}.Finite) ∧
      (∀ x ∈ S, 1 ≤ {i : Fin 1 | (fun _ _ => True) x i}.ncard) ∧
      (∀ T ⊆ S, (∃ x ∈ T, ∃ z ∈ T,
        (fun i => aeval x (f i)) ≠ (fun i => aeval z (f i))) →
        LocalCuts (fun (_ : Fin 1 → F) (_ : Fin 1) => True) 1 (B : ℚ) T) ∧
      ¬((S.card : ℚ) ≤ affineDegree (⊥ : Ideal (MvPolynomial (Fin 1) F)) *
        (B : ℚ) ^ (affineHilbertPolynomial (⊥ : Ideal (MvPolynomial (Fin 1) F))).natDegree) := by
  obtain ⟨f, S, hfin, hy, hcard⟩ := no_uniform_fiber_bound (F := F) B
  refine ⟨f, S, hfin, ?_, ?_, ?_⟩
  · intro x hx
    simp
  · intro T hT ⟨x, hx, z, hz, hne⟩
    exact (hne (funext fun i => (hy x (hT hx) i).trans (hy z (hT hz) i).symm)).elim
  · simpa only [affineDegree_bot, natDegree_affineHilbertPolynomial_bot,
      Nat.card_eq_fintype_card, Fintype.card_fin, pow_one, one_mul, not_le,
      Nat.cast_lt] using hcard

/-- The homogeneous ratio x₁/x₀ has an infinite fibre on the affine cone.
A finite projective fibre cannot be used as a finite affine fibre. -/
theorem scaling_fiber_infinite :
    {x : Fin 2 → F | aeval x (X 0 : MvPolynomial (Fin 2) F) ≠ 0 ∧
      aeval x (X 1 : MvPolynomial (Fin 2) F) =
        aeval x (X 0 : MvPolynomial (Fin 2) F)}.Infinite := by
  have hi : Function.Injective (fun t : F => fun _ : Fin 2 => t) := by
    intro t u h
    exact congrFun h 0
  apply ((Set.finite_singleton (0 : F)).infinite_compl.image hi.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨by simpa using ht, by simp⟩

/-- Clearing the identity chart (x₀²,x₀x₁)/x₀ adds an infinite base locus
if the open-set condition is forgotten. -/
theorem cleared_base_locus_infinite :
    {x : Fin 2 → F | aeval x ((X 0 : MvPolynomial (Fin 2) F) ^ 2) = 0 ∧
      aeval x ((X 0 : MvPolynomial (Fin 2) F) * X 1) = 0}.Infinite := by
  classical
  let v : F → Fin 2 → F := fun t i => if i = 0 then 0 else t
  have hi : Function.Injective v := by
    intro t u h
    simpa [v] using congrFun h 1
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨t, rfl⟩
  simp [v]

set_option format.width 1000
#print axioms power_fiber_saturates
#print axioms no_uniform_fiber_bound
#print axioms degree_free_incidence_false
#print axioms scaling_fiber_infinite
#print axioms cleared_base_locus_infinite
end ProximityGap.FiniteMapDegreeBoundary
