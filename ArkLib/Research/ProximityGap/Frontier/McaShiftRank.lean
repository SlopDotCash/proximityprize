/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Cyclic growth and the two polynomial shifts

Multiplication by the abscissa on the evaluation grid is cyclic with
cyclic vector one. The first shift contains the image of the products
of its kernel by the powers of that operator. Once they fill the grid,
the second shift has a determined kernel dimension.
-/

set_option autoImplicit false
namespace ProximityGap.McaShiftRank
open Module

variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Y] [Module K Y]

/-- The first-order equation for lifting a vector in a kernel. -/
theorem tangent (L D : V →ₗ[K] Y) (lift : ∀ v ∈ LinearMap.ker L, ∃ w, L w + D v = 0) :
    (LinearMap.ker L).map D ≤ LinearMap.range L := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨w, hw⟩ := lift v hv
  refine ⟨-w, ?_⟩
  rw [map_neg, eq_neg_of_add_eq_zero_left hw, neg_neg]

/-- A flag starting at a cyclic vector and closed one step at a time
must increase strictly until it equals the entire space. -/
theorem growth [FiniteDimensional K V] (T : V →ₗ[K] V) (v : V)
    (cyclic : ∀ U : Submodule K V, v ∈ U → U.map T ≤ U → U = ⊤)
    (S : ℕ → Submodule K V) (start : v ∈ S 0)
    (asc : ∀ i, S i ≤ S (i + 1)) (mul : ∀ i, (S i).map T ≤ S (i + 1))
    (l : ℕ) :
    S l = ⊤ ∨ finrank K (S 0) + l ≤ finrank K (S l) := by
  have member (i : ℕ) : v ∈ S i := by
    induction i with
    | zero => exact start
    | succ i ih => exact asc i ih
  induction l with
  | zero => exact Or.inr (by simp)
  | succ i ih =>
    rcases ih with h | h
    · exact Or.inl (top_unique (h ▸ asc i : ⊤ ≤ S (i + 1)))
    rcases (asc i).eq_or_lt with he | hl
    · have stable : (S i).map T ≤ S i := (mul i).trans he.ge
      exact Or.inl (he.symm.trans (cyclic _ (member i) stable))
    · have := Submodule.finrank_lt_finrank_of_lt hl
      right
      omega

/-- If every vector of a full product space maps into the image, a
surjective quotient map forces the original map to be surjective. -/
theorem full (E : Submodule K V) (L : E →ₗ[K] Y) (Q : V →ₗ[K] Y)
    (onto : Function.Surjective Q) (S : Submodule K V)
    (hS : S = ⊤) (inc : S.map Q ≤ LinearMap.range L) :
    Function.Surjective L := by
  intro y
  obtain ⟨v, rfl⟩ := onto y
  exact inc (show Q v ∈ S.map Q from ⟨v, by rw [hS]; trivial, rfl⟩)

/-- Eliminate the intermediate dimension. Here w is the dimension
after the slope shift and m is the dimension after both shifts. -/
theorem combine {k j y c w m : ℕ}
    (hy : y ≤ k)
    (lower : 2 * k ≤ w + (k - y) + c)
    (onto : k + j + 2 ≤ w → w + (k - y) + c = 2 * k)
    (second : m = max (j + 1) (w - k)) :
    m = max (j + 1) (y - c) := by
  by_cases h : k + j + 2 ≤ w
  · have := onto h
    omega
  · omega

end ProximityGap.McaShiftRank

#print axioms ProximityGap.McaShiftRank.tangent
#print axioms ProximityGap.McaShiftRank.growth
#print axioms ProximityGap.McaShiftRank.full
#print axioms ProximityGap.McaShiftRank.combine
