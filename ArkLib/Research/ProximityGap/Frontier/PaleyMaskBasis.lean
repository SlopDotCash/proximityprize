/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Simultaneous pivots for sign products and negative-entry indicators

Order the evaluation rows by exponent first and by support second.
A triangular change of masks in both directions preserves the pivot rows.
Multiplication by the label propagates each dependence to higher exponents.
-/

namespace ProximityGap.PaleyMaskBasis

variable {K V I : Type*} [Semiring K] [AddCommMonoid V] [Module K V] [LinearOrder I]

/-- The span of rows strictly earlier in the scan. -/
def prior (K : Type*) [Semiring K] [Module K V] (A : ℕ → I → V) (j : ℕ) (i : I) :
    Submodule K V :=
  Submodule.span K {x | ∃ k l, (k < j ∨ (k = j ∧ l < i)) ∧ A k l = x}

/-- Each replacement uses rows on the same level up to its own index. -/
def triangular (K : Type*) [Semiring K] [Module K V] (A B : ℕ → I → V) : Prop :=
  ∀ j i, B j i ∈ Submodule.span K {x | ∃ l, l ≤ i ∧ A j l = x}

variable {A B : ℕ → I → V} {j : ℕ} {i : I}

theorem prior_mono (h : triangular K A B) :
    prior K B j i ≤ prior K A j i := by
  apply Submodule.span_le.mpr
  rintro _ ⟨k, l, hkl, rfl⟩
  apply Submodule.span_mono _ (h k l)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨k, t, ?_, rfl⟩
  exact hkl.imp_right fun z => ⟨z.1, lt_of_le_of_lt ht z.2⟩

theorem transfer (h : triangular K A B) (h' : triangular K B A)
    (hd : A j i ∈ prior K A j i) : B j i ∈ prior K B j i := by
  apply prior_mono h'
  refine Submodule.span_le.mpr ?_ (h j i)
  rintro _ ⟨l, hl, rfl⟩
  rcases hl.eq_or_lt with rfl | lt
  · exact hd
  · exact Submodule.subset_span ⟨j, l, Or.inr ⟨rfl, lt⟩, rfl⟩

/-- The same indices can be used in both bases. -/
theorem same_pivots (h : triangular K A B) (h' : triangular K B A) :
    A j i ∉ prior K A j i ↔ B j i ∉ prior K B j i :=
  not_congr ⟨transfer h h', transfer h' h⟩

/-- Any missing pivot is missing again at the next exponent. -/
theorem propagate (T : V →ₗ[K] V) (step : ∀ k l, T (A k l) = A (k+1) l)
    (hd : A j i ∈ prior K A j i) : A (j+1) i ∈ prior K A (j+1) i := by
  rw [← step j i]
  unfold prior at hd
  generalize A j i = y at hd ⊢
  induction hd using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, l, hkl, rfl⟩ := hx
    rw [step]
    apply Submodule.subset_span
    exact ⟨k+1, l, hkl.imp Nat.succ_lt_succ (fun z => ⟨congrArg Nat.succ z.1, z.2⟩), rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The pivot exponents of each support form an initial interval. -/
theorem pivot_prefix (T : V →ₗ[K] V) (step : ∀ k l, T (A k l) = A (k+1) l)
    {k : ℕ} (h : j ≤ k) (hp : A k i ∉ prior K A k i) : A j i ∉ prior K A j i := by
  intro hd
  apply hp
  clear hp
  induction h with
  | refl => exact hd
  | step _ ih => exact propagate T step ih

#print axioms same_pivots
#print axioms pivot_prefix

end ProximityGap.PaleyMaskBasis
