/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.TaylorBlockNormalization

/-! # Assembling local algebraic block ranks -/
set_option autoImplicit false
namespace ProximityGap.TaylorRankAssembly
open Module LinearMap Submodule Finset MvPolynomial
noncomputable section

/-- Row blocks may overlap; a cover of the supported rows suffices to sum their ranks. -/
theorem rank_le_sum_rows {F I J G : Type*} [Field F] [Finite I] [Fintype J] [Fintype G]
    (M : Matrix I J F) (R : G → Set I)
    (hcover : ∀ i j, M i j ≠ 0 → ∃ g, i ∈ R g) :
    M.rank ≤ ∑ g, (M.submatrix (fun i : R g => i.val) _root_.id).rank := by
  classical
  let _ := Fintype.ofFinite I
  let B (g : G) := M.submatrix (fun i : R g => i.val) _root_.id
  let T := M.mulVecLin
  let inclusion : T.range →ₗ[F] ∀ g, (B g).mulVecLin.range := {
    toFun := fun y g => ⟨fun i => y.val i.val, by
      obtain ⟨v,hv⟩ := y.property
      refine ⟨v, ?_⟩
      ext i
      exact congrFun hv i.val⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have hinj : Function.Injective inclusion := by
    intro x y h
    apply Subtype.ext
    funext i
    by_cases hz : ∀ j, M i j = 0
    · obtain ⟨a,ha⟩ := x.property
      obtain ⟨b,hb⟩ := y.property
      rw [← ha, ← hb]
      simp [T, Matrix.mulVec, hz]
    · obtain ⟨j,hj⟩ := not_forall.mp hz
      obtain ⟨g,hg⟩ := hcover i j hj
      exact congrFun (congrArg Subtype.val (congrFun h g)) ⟨i,hg⟩
  have hh := LinearMap.finrank_le_finrank_of_injective hinj
  simpa only [Module.finrank_pi_fintype, Matrix.rank, T, B] using hh

/-- Any linear representation of every matrix column bounds its rank. -/
theorem rank_le_linear_image {F I J V : Type*} [Field F] [Finite I] [Fintype J]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (M : Matrix I J F) (T : V →ₗ[F] (I → F))
    (hcol : ∀ j, ∃ v, T v = M.col j) :
    M.rank ≤ finrank F T.range := by
  rw [Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro v ⟨j,rfl⟩
  exact hcol j

/-- Reading coefficients after a polynomial map cannot increase the image dimension. -/
theorem coeff_image_rank {F I V σ : Type*} [Field F] [Finite I]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : V →ₗ[F] MvPolynomial σ F) (row : I → (σ →₀ ℕ)) :
    finrank F (LinearMap.range ((LinearMap.pi fun i => MvPolynomial.lcoeff F (row i)).comp T)) ≤
      finrank F T.range := by
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

#print axioms rank_le_sum_rows
#print axioms rank_le_linear_image
#print axioms coeff_image_rank
end
end ProximityGap.TaylorRankAssembly
