/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Tactic.Linarith

/-! # Quotient interpolation from one simultaneous kernel

Only the initial contact equations are needed. At level i require
membership of G^i times the candidate in that same kernel. Division
therefore transports the equations without any rank or order hypothesis
at intermediate levels. The proof works in an infinite-dimensional
ambient algebra and only the enlarged coefficient windows need be finite.
-/
set_option autoImplicit false
open Finset Module

namespace ProximityGap.GradedQuotient
variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

noncomputable def pull (G : R) (C : Submodule K R) (i : ℕ) : Submodule K R :=
  C.comap (LinearMap.mulLeft K (G^i))

private theorem step (G : R) (C U V W : Submodule K R) (i : ℕ)
    [FiniteDimensional K W] (hV : V ≤ W) (hW : ∀ Q : R, G * Q ∈ U → Q ∈ W)
    (hall : ∀ Q ∈ U, G^i * Q ∈ C → G ∣ Q) :
    finrank K (U ⊓ pull G C i : Submodule K R) ≤
      finrank K (V ⊓ pull G C (i+1) : Submodule K R) + (finrank K W - finrank K V) := by
  let P := pull G C (i+1)
  let Z := W ⊓ P
  let M := LinearMap.mulLeft K G
  have hmap : U ⊓ pull G C i ≤ Submodule.map M Z := by
    intro Q hQ
    obtain ⟨A,rfl⟩ := hall Q hQ.1 hQ.2
    refine ⟨A,⟨hW A hQ.1,?_⟩,rfl⟩
    change G^(i+1) * A ∈ C
    rw [pow_succ,mul_assoc]
    exact hQ.2
  have hf : FiniteDimensional K V := Submodule.finiteDimensional_of_le hV
  have h₁ := (Submodule.finrank_mono hmap).trans (Submodule.finrank_map_le M Z)
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq Z V
  have h₃ := Submodule.finrank_mono (show Z ⊔ V ≤ W from sup_le inf_le_left hV)
  have h₄ : Z ⊓ V = V ⊓ P := by
    rw [inf_comm Z V]
    exact (inf_assoc V W P).symm.trans (by rw [inf_eq_left.mpr hV])
  rw [h₄] at h₂
  change _ ≤ finrank K (V ⊓ P : Submodule K R) + _
  omega

/-- V i is the coefficient window at level i. W i enlarges V (i+1)
by the extra allowance in the width direction. The final V is zero. -/
theorem escape (G : R) (C : Submodule K R) (V W : ℕ → Submodule K R) (N : ℕ)
    (hfin : ∀ i < N, FiniteDimensional K (W i))
    (hV : ∀ i < N, V (i+1) ≤ W i)
    (hW : ∀ i < N, ∀ Q : R, G * Q ∈ V i → Q ∈ W i)
    (hend : V N = ⊥)
    (hs : ∑ i ∈ range N, (finrank K (W i) - finrank K (V (i+1))) <
      finrank K (V 0 ⊓ C : Submodule K R)) :
    ∃ i < N, ∃ Q ∈ V i, G^i * Q ∈ C ∧ ¬ G ∣ Q := by
  by_contra! hall
  let d (i : ℕ) := finrank K (V i ⊓ pull G C i : Submodule K R)
  let w (i : ℕ) := finrank K (W i) - finrank K (V (i+1))
  have aux (n : ℕ) (hn : n ≤ N) : d 0 ≤ d n + ∑ i ∈ range n, w i := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < N := hn
      have hf := hfin n hn'
      have h : d n ≤ d (n+1) + w n := step G C _ _ _ n (hV n hn') (hW n hn') (hall n hn')
      rw [sum_range_succ]
      have := ih hn'.le
      omega
  have h₀ : pull G C 0 = C := by
    ext Q
    change G^0*Q ∈ C ↔ Q ∈ C
    rw [pow_zero,one_mul]
  have h := aux N le_rfl
  dsimp only [d,w] at h
  rw [h₀,hend,bot_inf_eq,finrank_bot,zero_add] at h
  exact (not_lt.mpr h) hs

#print axioms escape
end ProximityGap.GradedQuotient
