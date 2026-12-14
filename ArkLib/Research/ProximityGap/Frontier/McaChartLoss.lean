/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Signed local losses under stronger vanishing conditions

For a fixed space U and a subspace M, a local test with a larger
kernel pays a smaller rank difference. No finite-dimensionality of
the target spaces or inclusion relating them is required.
-/
set_option autoImplicit false
namespace ProximityGap.McaChartLoss

open Module
variable {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [FiniteDimensional K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem image_add_kernel (M : Submodule K U) (f : U →ₗ[K] V) :
    finrank K (M.map f) + finrank K (LinearMap.ker f) =
      finrank K (M ⊔ LinearMap.ker f : Submodule K U) := by
  have h : LinearMap.ker f ≤ M ⊔ LinearMap.ker f := le_sup_right
  have hz : (LinearMap.ker f).map f = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    change f x = 0
    exact LinearMap.mem_ker.mp hx
  have e := (f.domRestrict (M ⊔ LinearMap.ker f)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_sup, hz, sup_bot_eq,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe h).finrank_eq] at e
  exact e

/-- Applies with f the full Taylor test and g any universal local test,
once the quartic test polynomials establish the kernel inclusion. -/
theorem signed_loss (M : Submodule K U) (f : U →ₗ[K] V) (g : U →ₗ[K] W)
    (h : LinearMap.ker g ≤ LinearMap.ker f) :
    finrank K (LinearMap.range f) - finrank K (M.map f) ≤
      finrank K (LinearMap.range g) - finrank K (M.map g) := by
  have hr := Submodule.finrank_mono (sup_le_sup (le_refl M) h)
  have h₁ := image_add_kernel M f
  have h₂ := image_add_kernel M g
  have h₃ := f.finrank_range_add_finrank_ker
  have h₄ := g.finrank_range_add_finrank_ker
  omega

#print axioms image_add_kernel
#print axioms signed_loss
end ProximityGap.McaChartLoss
