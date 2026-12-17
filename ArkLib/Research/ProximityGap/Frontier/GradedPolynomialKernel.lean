/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX - License - Identifier: MIT OR Apache - 2.0
-/
import ArkLib.ToMathlib.LinearAlgebra.ShiftedPolynomialKernelHeight
/-! # Polynomial kernels with rank bounds on separate row classes
Select a row basis separately in each class over the fraction field. Since
selected rows retain their original weights, their coefficient costs can be
bounded class by class before applying the shifted - height kernel theorem.
-/
set_option autoImplicit false
open Polynomial Finset
open scoped Matrix
namespace ProximityGap.GradedPolynomialKernel
/-- Class-dependent rank and row weights give a primitive polynomial kernel
vector. A single total rank bound cannot in general supply this slot count. -/
theorem exists_primitive {F K I J G : Type} [Field F] [Field K]
    [Finite I] [Fintype J] [Fintype G]
    (M : Matrix I J F[X]) (φ : F[X] →+* K) (hφ : Function.Injective φ)
    (grade : I → G) (weight : G → ℕ) (columns : J → ℕ) (r : G → ℕ) (H : ℕ)
    (hrank : ∀ g, ((M.submatrix (fun i : {i // grade i = g} => i.val) id).map φ).rank ≤ r g)
    (hdegree : ∀ i j, weight (grade i) ≤ columns j →
      (M i j).natDegree ≤ columns j - weight (grade i))
    (hzero : ∀ i j, columns j < weight (grade i) → M i j = 0)
    (hsurplus : ∑ g, r g * (H + 1 - weight g) < ∑ j, (H + 1 - columns j)) :
    ∃ v : J → F[X], v ≠ 0 ∧ M *ᵥ v = 0 ∧
      (∀ j, v j ∈ Polynomial.degreeLT F (H + 1 - columns j)) ∧
      Ideal.span (Set.range v) = ⊤ := by
  let _ := Fintype.ofFinite I
  classical
  let A (g : G) := M.submatrix (fun i : {i // grade i = g} => i.val) id
  let rank (g : G) := ((A g).map φ).rank
  have select (g : G) := Matrix.exists_rows_submatrix_mulVec_eq_zero_iff (A g) φ hφ
  let rows (g : G) : Fin (rank g) → {i // grade i = g} := Classical.choose (select g)
  have kernel (g : G) (v : J → F[X]) :
      (A g).submatrix (rows g) id *ᵥ v = 0 ↔ A g *ᵥ v = 0 :=
    Classical.choose_spec (select g) v
  let R := Σ g : G, Fin (rank g)
  let pick (i : R) : I := (rows i.1 i.2).val
  let M' := M.submatrix pick id
  have hgrade (i : R) : grade (pick i) = i.1 := (rows i.1 i.2).property
  have hslots : ∑ i : R, (H + 1 - weight i.1) < ∑ j, (H + 1 - columns j) := by
    rw [Fintype.sum_sigma]
    apply lt_of_le_of_lt _ hsurplus
    apply sum_le_sum
    intro g _
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (hrank g)
  obtain ⟨v, hv, hMv, hdeg, hspan⟩ :=
    Matrix.exists_primitive_ne_zero_mulVec_eq_zero_shifted_degreeLT_of_natDegree_le
      M' (fun i : R => weight i.1) columns H
      (fun i j h => by
        change (M (pick i) j).natDegree ≤ columns j - weight i.1
        simpa only [hgrade] using hdegree (pick i) j (by rwa [hgrade]))
      (fun i j h => hzero (pick i) j (by rwa [hgrade])) hslots
  refine ⟨v, hv, ?_, hdeg, hspan⟩
  funext i
  have hg : A (grade i) *ᵥ v = 0 := (kernel (grade i) v).mp (by
    funext a
    exact congrFun hMv ⟨grade i, a⟩)
  exact congrFun hg ⟨i, rfl⟩
#print axioms exists_primitive
end ProximityGap.GradedPolynomialKernel
