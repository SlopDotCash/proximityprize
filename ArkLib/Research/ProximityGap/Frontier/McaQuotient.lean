/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Interpolation modulo a moving sequence of local images

At each stage the local constraints come from asking that the image lie in the
embedded next local space. The forbidden subspace in the source consists of
global multiples. Rank-nullity cancels all intermediate local dimensions.

This is the finite-dimensional step of the MCA argument. Concrete polynomial
spaces, their local ranks, and the geometric count are separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.McaQuotient
open Module Finset

variable {F : Type*} [Field F]

/-- If every solution modulo the smaller image is forbidden, bound the source dimension. -/
theorem step {V W U : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (E : V →ₗ[F] W) (G : U →ₗ[F] W) (hinj : Function.Injective G)
    (B : Submodule F V) (hall : ∀ x, E x ∈ LinearMap.range G → x ∈ B) :
    finrank F V + finrank F U ≤ finrank F W + finrank F B := by
  let Q := (LinearMap.range G).mkQ.comp E
  have hker : LinearMap.ker Q ≤ B := by
    intro x hx
    apply hall
    have hx' : (LinearMap.range G).mkQ (E x) = 0 := hx
    exact (Submodule.Quotient.mk_eq_zero _).mp hx'
  have h₁ := Submodule.finrank_mono hker
  have h₂ := Q.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_le (LinearMap.range Q)
  have h₄ := (LinearMap.range G).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hinj] at h₄
  omega

/-- A strict initial surplus forces a solution outside the forbidden subspace at
some stage. The spaces and the maps may change at every step. -/
theorem escape (V W : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, FiniteDimensional F (V i)] [∀ i, AddCommGroup (W i)]
    [∀ i, Module F (W i)] [∀ i, FiniteDimensional F (W i)]
    (E : ∀ i, V i →ₗ[F] W i) (G : ∀ i, W (i + 1) →ₗ[F] W i)
    (B : ∀ i, Submodule F (V i)) (loss : ℕ → ℕ) (n : ℕ)
    (hinj : ∀ i < n, Function.Injective (G i))
    (hbound : ∀ i < n, finrank F (B i) ≤ finrank F (V (i + 1)) + loss i)
    (hend : finrank F (V n) = 0)
    (hs : finrank F (W 0) + ∑ i ∈ range n, loss i < finrank F (V 0)) :
    ∃ i < n, ∃ x : V i, E i x ∈ LinearMap.range (G i) ∧ x ∉ B i := by
  by_contra h
  have partialBudget (j : ℕ) (hj : j ≤ n) :
      finrank F (V 0) + finrank F (W j) ≤
        finrank F (W 0) + finrank F (V j) + ∑ i ∈ range j, loss i := by
    induction j with
    | zero => simp [Nat.add_comm]
    | succ j ih =>
      have hlt : j < n := hj
      have hstep := step (E j) (G j) (hinj j hlt) (B j) (by
        intro x hx
        by_contra hx'
        exact h ⟨j, hlt, x, hx, hx'⟩)
      have hcost := hbound j hlt
      have hprev := ih hlt.le
      rw [sum_range_succ]
      omega
  have := partialBudget n le_rfl
  omega

#print axioms step
#print axioms escape

end ProximityGap.McaQuotient
