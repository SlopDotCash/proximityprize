/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.GradedMatrix

/-! # A stacked contact matrix with different orders at each site

The rank argument adapts Matrix.rank_prod_rows_le_sum by Quang Dao
in ArkLib.ToMathlib.LinearAlgebra.Matrix.Rank. Here the local row type
depends on the site. This converts the sum of local ranks into a lower
bound on the dimension of a simultaneous solution space.
-/
set_option autoImplicit false
open Finset ReedSolomon ReedSolomon.HiddenDerivative PolynomialDifferential MvPolynomial
namespace ProximityGap.GradedCurvature
open scoped Matrix

variable {K ι J : Type*} [Field K] [Fintype ι] [Fintype J]

theorem rank_sigma_rows_le_sum {ρ : ι → Type*} (A : Matrix (Σ i, ρ i) J K) :
    A.rank ≤ ∑ i, Matrix.rank (fun row column => A ⟨i,row⟩ column) := by
  let Φ := A.mulVecLin
  let block : ∀ i, Matrix (ρ i) J K := fun i row column => A ⟨i,row⟩ column
  let φ := fun i => (block i).mulVecLin
  let includeRange : Φ.range →ₗ[K] ∀ i, (φ i).range := {
    toFun y i := ⟨(fun row => y.1 ⟨i,row⟩), by
      rcases y.2 with ⟨v,hv⟩
      refine ⟨v,?_⟩
      ext row
      change (block i).mulVecLin v row = y.1 ⟨i,row⟩
      have he : (block i).mulVecLin v row = A.mulVecLin v ⟨i,row⟩ := by
        change (block i *ᵥ v) row = (A *ᵥ v) ⟨i,row⟩
        simp [block,Matrix.mulVec]
      exact he.trans (congrFun hv ⟨i,row⟩)⟩
    map_add' x y := by ext i row; rfl
    map_smul' a x := by ext i row; rfl
  }
  have hi : Function.Injective includeRange := by
    intro x y h
    apply Subtype.ext
    funext row
    exact congrFun (congrArg Subtype.val (congrFun h row.1)) row.2
  change Module.finrank K A.mulVecLin.range ≤ _
  calc
    Module.finrank K Φ.range ≤ Module.finrank K (∀ i, (φ i).range) :=
      LinearMap.finrank_le_finrank_of_injective hi
    _ = ∑ i, Module.finrank K (φ i).range := Module.finrank_pi_fintype K
    _ = ∑ i, Matrix.rank (block i) := by
      apply sum_congr rfl
      intro i _
      rw [show φ i = (block i).mulVecLin by rfl]
      rfl

noncomputable def stack (m : ι → ℕ) (x y : ι → K) (es : J → JetVariable 4 →₀ ℕ) :
    Matrix (Σ i, LowContactIndex 4 (m i)) J K :=
  Matrix.of fun p j => localConstraintCoordinatesAt (m p.1) (x p.1) (y p.1)
    (monomial (es j) (1:K)) p.2

/-- Every rank bound for the sitewise sum yields a simultaneous kernel
of dimension at least the number of columns minus the same bound. -/
theorem kernel_dimension (m : ι → ℕ) (x y : ι → K) (es : J → JetVariable 4 →₀ ℕ)
    {R : ℝ}
    (h : (∑ i, ((Matrix.of fun k j => localConstraintCoordinatesAt (m i) (x i) (y i)
      (monomial (es j) (1:K)) k).rank : ℝ)) ≤ R) :
    (Fintype.card J : ℝ) ≤ R +
      Module.finrank K (LinearMap.ker (stack m x y es).mulVecLin) := by
  let A := stack m x y es
  have ht := rank_sigma_rows_le_sum A
  have hk := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hk
  have hreal : (A.rank : ℝ) ≤ R := by
    apply (Nat.cast_le.mpr ht).trans
    rw [Nat.cast_sum]
    exact h
  change A.rank + Module.finrank K (LinearMap.ker A.mulVecLin) = Fintype.card J at hk
  rw [← hk,Nat.cast_add]
  exact add_le_add hreal le_rfl

#print axioms rank_sigma_rows_le_sum
#print axioms kernel_dimension
end ProximityGap.GradedCurvature
