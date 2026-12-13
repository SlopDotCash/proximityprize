/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-! # Constant cofactor rank from a symmetric matrix of evaluations

The polynomial variable in this file is the ordinate. L can be the rational
function field in the coordinate, and K its constant field. The local intersection
calculation producing the factorization and the bound on its size is separate.
-/

set_option autoImplicit false
noncomputable section
namespace ProximityGap.SymmetricContact
open Matrix Module Polynomial
variable {K L I J : Type} [Field K] [Field L] [Fintype I]

/-- The rank over the constant field cannot drop after a field embedding. -/
theorem rank_le_map [Finite J] (σ : K →+* L) (A : Matrix J I K) :
    A.rank ≤ (A.map σ).rank := by
  classical
  let _ := Fintype.ofFinite J
  let f := A.mulVecLin
  let e : LinearMap.range f ≃ₗ[K] (Fin A.rank → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]; rfl)
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨h, hh⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (Submodule.ker_subtype _)
  let D := e.toLinearMap.comp h
  let B := g.comp e.symm.toLinearMap
  have he : D.comp (f.comp B) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    have h₁ : f.rangeRestrict (g (e.symm x)) = e.symm x :=
      DFunLike.congr_fun hg (e.symm x)
    have h₂ : h ((LinearMap.range f).subtype (e.symm x)) = e.symm x :=
      DFunLike.congr_fun hh (e.symm x)
    change e (h ((LinearMap.range f).subtype (f.rangeRestrict (g (e.symm x))))) = x
    rw [h₁, h₂, e.apply_symm_apply]
  have mat := congrArg LinearMap.toMatrix' he
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at mat
  have hf : LinearMap.toMatrix' f = A := by
    rw [show f = A.toLin' from (Matrix.toLin'_apply' A).symm, LinearMap.toMatrix'_toLin']
  rw [hf] at mat
  have ext := congrArg (fun M : Matrix (Fin A.rank) (Fin A.rank) K => M.map σ) mat
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_one _ (map_zero σ) (map_one σ)] at ext
  have le := (Matrix.rank_mul_le_right (D.toMatrix'.map σ)
    (A.map σ * B.toMatrix'.map σ)).trans (Matrix.rank_mul_le_left _ _)
  rw [ext, Matrix.rank_one, Fintype.card_fin] at le
  exact le

private theorem zero_map (σ : K →+* L) (A : Matrix J I K) (x : I → K)
    (hx : A *ᵥ x = 0) : A.map σ *ᵥ (fun i => σ (x i)) = 0 := by
  funext j
  have h := congrArg σ (congrFun hx j)
  simpa [Matrix.mulVec, dotProduct] using h

variable [Algebra K L]

private theorem range_bound [Finite J] {E : Type} [AddCommGroup E] [Module K E]
    (H : (I → K) →ₗ[K] E) (A : Matrix J I K)
    (kill : ∀ x : I → K, A *ᵥ x = 0 → H x = 0) :
    finrank K (LinearMap.range H) ≤ (A.map (algebraMap K L)).rank := by
  have hker : LinearMap.ker A.mulVecLin ≤ LinearMap.ker H := by
    intro x hx
    exact kill x hx
  have left := H.finrank_range_add_finrank_ker
  have right := A.mulVecLin.finrank_range_add_finrank_ker
  have hk := Submodule.finrank_mono hker
  apply le_trans _ (rank_le_map (algebraMap K L) A)
  rw [Matrix.rank]
  omega

/-- If a symmetric matrix over L factors with constant outer matrices and an
invertible middle block, its constant kernel controls the rank of every map
vanishing on that kernel. -/
theorem symmetric_rank [Fintype J] {E : Type} [AddCommGroup E] [Module K E] [DecidableEq J]
    (H : (I → K) →ₗ[K] E) (M : Matrix I I L)
    (U : Matrix I J K) (V : Matrix J I K) (P : Matrix J J L)
    (symm : Mᵀ = M) (inv : P.det ≠ 0)
    (fac : M = U.map (algebraMap K L) * P * V.map (algebraMap K L))
    (kill : ∀ x : I → K, M *ᵥ (fun i => algebraMap K L (x i)) = 0 → H x = 0) :
    2 * finrank K (LinearMap.range H) ≤ Fintype.card J + M.rank := by
  let σ := algebraMap K L
  have h₁ : finrank K (LinearMap.range H) ≤ (Uᵀ.map σ).rank := by
    apply range_bound
    intro x hx
    apply kill
    have hzero := zero_map σ Uᵀ x hx
    rw [Matrix.transpose_map] at hzero
    rw [← symm, fac, transpose_mul, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec,
      hzero, mulVec_zero, mulVec_zero]
  have h₂ : finrank K (LinearMap.range H) ≤ (V.map σ).rank := by
    apply range_bound
    intro x hx
    apply kill
    rw [fac, ← mulVec_mulVec, zero_map σ V x hx, mulVec_zero]
  rw [Matrix.transpose_map, Matrix.rank_transpose] at h₁
  have bound := Matrix.rank_mul_ge (U.map σ * P) (V.map σ)
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero P (U.map σ) inv] at bound
  rw [fac]
  exact (two_mul _).le.trans ((Nat.add_le_add h₁ h₂).trans (bound.trans_eq (add_comm _ _)))

/-- Evaluation at the sections with a nonzero normalization for each row. -/
def contact (H : I → L[X]) (f r : I → L) : Matrix I I L :=
  Matrix.of fun j i => r j * (H i).eval (f j)

omit [Fintype I] in
/-- Specializing the cofactor identity at another section gives symmetry.
The value on the diagonal is unconstrained by the off-diagonal computation. -/
theorem contact_symmetric (H : I → L[X]) (f p B : I → L) (inject : Function.Injective f)
    (nz : ∀ i, B i ≠ 0) (eq : ∀ i j,
      (f j - f i) * (H i).eval (f j) = B j * (p i - p j)) :
    (contact H f (fun j => -(B j)⁻¹))ᵀ = contact H f (fun j => -(B j)⁻¹) := by
  let C := contact H f (fun j => -(B j)⁻¹)
  have mul (i j : I) : (f j - f i) * C j i = p j - p i := by
    change (f j - f i) * (-(B j)⁻¹ * (H i).eval (f j)) = _
    rw [mul_left_comm, eq, ← mul_assoc, neg_mul, inv_mul_cancel₀ (nz j)]
    ring
  ext i j
  change C j i = C i j
  by_cases he : i = j
  · rw [he]
  apply mul_left_cancel₀ (sub_ne_zero.mpr (inject.ne (Ne.symm he)))
  rw [mul, ← neg_sub (f i) (f j), neg_mul, mul, neg_sub]

/-- The generic rank is bounded by the number of available ordinate coefficients. -/
theorem evaluation_rank (H : I → L[X]) (f r : I → L) (b : ℕ)
    (degree : ∀ i, (H i).natDegree < b) : (contact H f r).rank ≤ b := by
  let A : Matrix I (Fin b) L := Matrix.of fun j d => r j * f j ^ (d : ℕ)
  let B : Matrix (Fin b) I L := Matrix.of fun d i => (H i).coeff d
  have mul : contact H f r = A * B := by
    ext j i
    simp only [contact, A, B, Matrix.mul_apply, Matrix.of_apply,
      Polynomial.eval_eq_sum_range' (degree i), ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [mul]
  exact (Matrix.rank_mul_le_right _ _).trans (B.rank_le_card_height.trans_eq (Fintype.card_fin _))

/-- Constant dependencies of the evaluated columns are cofactor dependencies. -/
theorem cofactor_kernel (H : I → L[X]) (f r : I → L) (b : ℕ)
    (degree : ∀ i, (H i).natDegree < b) (many : b ≤ Fintype.card I)
    (inject : Function.Injective f) (nz : ∀ i, r i ≠ 0)
    (x : I → K) (hx : contact H f r *ᵥ (fun i => algebraMap K L (x i)) = 0) :
    (Fintype.linearCombination K H) x = 0 := by
  classical
  by_cases em : IsEmpty I
  · let _ := em
    simp [Fintype.linearCombination_apply]
  have pos : 0 < Fintype.card I := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp em)
  rw [Fintype.linearCombination_apply]
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inject
  · intro j
    apply (mul_eq_zero.mp (show r j * _ = 0 from ?_)).resolve_left (nz j)
    have h := congrFun hx j
    simp only [Matrix.mulVec, contact, Matrix.of_apply, dotProduct, Pi.zero_apply] at h
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro i _
    rw [Polynomial.eval_smul, Algebra.smul_def]
    ring
  · apply lt_of_le_of_lt _ (show Fintype.card I - 1 < Fintype.card I by omega)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    apply (Polynomial.natDegree_smul_le _ _).trans
    have := degree i
    omega

/-- The dimension estimate for the cofactor span over the constant field.
The factorization and its invertibility are the inputs from local algebra. -/
theorem cofactor_rank [Fintype J] [DecidableEq J] (H : I → L[X]) (f r : I → L) (b : ℕ)
    (U : Matrix I J K) (V : Matrix J I K) (P : Matrix J J L)
    (degree : ∀ i, (H i).natDegree < b) (many : b ≤ Fintype.card I)
    (inject : Function.Injective f) (nz : ∀ i, r i ≠ 0)
    (symm : (contact H f r)ᵀ = contact H f r) (inv : P.det ≠ 0)
    (fac : contact H f r = U.map (algebraMap K L) * P * V.map (algebraMap K L)) :
    2 * finrank K (Submodule.span K (Set.range H)) ≤ Fintype.card J + b := by
  have h := symmetric_rank (Fintype.linearCombination K H) (contact H f r) U V P symm inv fac
    (cofactor_kernel H f r b degree many inject nz)
  rw [Fintype.range_linearCombination] at h
  exact h.trans (Nat.add_le_add_left (evaluation_rank H f r b degree) _)

#print axioms rank_le_map
#print axioms symmetric_rank
#print axioms contact_symmetric
#print axioms cofactor_kernel
#print axioms evaluation_rank
#print axioms cofactor_rank

end ProximityGap.SymmetricContact
