/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Combining contact relations without counting their intersection twice

This bridge applies to an actual local coefficient map at any Taylor order.
The correction is the dimension of the intersection of the two relation
spaces. Merely proving two separate rank upper bounds does not supply it.
-/
set_option autoImplicit false
namespace ProximityGap.ContactKernelCombination
open Module
variable {F S T : Type*} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup T] [Module F T] [FiniteDimensional F S]

/-- The union of two actual relation spaces gives a rank saving with an exact
intersection correction. No independence is inferred from the separate bounds. -/
theorem corrected_saving (f : S →ₗ[F] T) (U V : Submodule F S)
    (hu : U ≤ LinearMap.ker f) (hv : V ≤ LinearMap.ker f) :
    finrank F (LinearMap.range f) + finrank F U + finrank F V ≤
      finrank F S + finrank F (U ⊓ V : Submodule F S) := by
  have h := Submodule.finrank_mono (sup_le hu hv)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hn := f.finrank_range_add_finrank_ker
  omega

/-- Disjointness is sufficient to add the savings. -/
theorem additive_saving (f : S →ₗ[F] T) (U V : Submodule F S)
    (hu : U ≤ LinearMap.ker f) (hv : V ≤ LinearMap.ker f) (hd : Disjoint U V) :
    finrank F (LinearMap.range f) + finrank F U + finrank F V ≤ finrank F S := by
  have h := corrected_saving f U V hu hv
  have he : U ⊓ V = ⊥ := disjoint_iff.mp hd
  rw [he] at h
  simpa using h

omit [FiniteDimensional F S] in
/-- Contained relations have no additional dimension after the first elimination. -/
theorem contained_no_extra (U V : Submodule F S) (h : V ≤ U) :
    finrank F U + finrank F V - finrank F (U ⊓ V : Submodule F S) = finrank F U := by
  rw [inf_eq_right.mpr h]
  omega

/-- A genuinely higher-order map can use the same bridge; only independent
relations modulo the old space are an extra saving. -/
theorem residual_saving (f : S →ₗ[F] T) (U V : Submodule F S)
    (hu : U ≤ LinearMap.ker f) (hv : V ≤ LinearMap.ker f) :
    finrank F (LinearMap.range f) ≤ finrank F S -
      (finrank F U + finrank F V - finrank F (U ⊓ V : Submodule F S)) := by
  have h := corrected_saving f U V hu hv
  have hi := Submodule.finrank_mono (inf_le_left : U ⊓ V ≤ U)
  omega

omit [FiniteDimensional F S] in
/-- Direct coefficient-matrix interface for canonical interpolation at any order. -/
theorem matrix_saving {I J : Type*} [Fintype J] (M : Matrix I J F)
    (U V : Submodule F (J → F)) (hu : U ≤ LinearMap.ker M.mulVecLin)
    (hv : V ≤ LinearMap.ker M.mulVecLin) :
    M.rank + finrank F U + finrank F V ≤ Fintype.card J +
      finrank F (U ⊓ V : Submodule F (J → F)) := by
  simpa only [Matrix.rank, Module.finrank_pi] using corrected_saving M.mulVecLin U V hu hv

#print axioms corrected_saving
#print axioms additive_saving
#print axioms contained_no_extra
#print axioms residual_saving
#print axioms matrix_saving
end ProximityGap.ContactKernelCombination
