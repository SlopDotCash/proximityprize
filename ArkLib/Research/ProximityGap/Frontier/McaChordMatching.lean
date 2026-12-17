/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith

/-! # Two packing arguments for masks at grid poles

A stationary point gives disjoint sets of orientations. Two prescribed
products give a matching on each exact signature. The arithmetic of
the finite-field kernels is separate from these packing arguments.
-/

set_option autoImplicit false
namespace ProximityGap.McaChordMatching
open Finset

variable {I A B S : Type*} [Fintype I] [Fintype A] [Fintype B] [Finite S]

/-- Bound a family by the largest local cost relative to the number
of disjoint completions. -/
theorem packing [DecidableEq S] (tag : I → S) (cube : S → Finset A) (cap : ℕ)
    (disj : ∀ i j x, x ∈ cube i → x ∈ cube j → i = j)
    (localCap : ∀ i, (univ.filter fun k => tag k = i).card * Fintype.card A ≤
      cap * (cube i).card) (pos : 0 < Fintype.card A) :
    Fintype.card I ≤ cap := by
  classical
  let _ := Fintype.ofFinite S
  let pieces := univ.sigma cube
  have inj : Set.InjOn Sigma.snd (pieces : Set (Σ _ : S, A)) := by
    rintro ⟨i,x⟩ hi ⟨j,y⟩ hj h
    change x = y at h
    subst y
    have eq := disj i j x (mem_sigma.mp hi).2 (mem_sigma.mp hj).2
    rw [eq]
  have slots := card_le_univ (pieces.image Sigma.snd)
  rw [card_image_of_injOn inj, show pieces = univ.sigma cube from rfl, card_sigma] at slots
  have bound := sum_le_sum (s := univ) (fun i _ => localCap i)
  rw [← sum_mul, ← mul_sum, sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun _ _ => mem_univ _), card_univ] at bound
  exact Nat.le_of_mul_le_mul_right (bound.trans (Nat.mul_le_mul_left cap slots)) pos

/-- A common sign choice rules out opposite nonzero entries. -/
theorem ternary (x y e : ℤ) (hx : x = 0 ∨ x = e) (hy : y = 0 ∨ y = e)
    (he : e = 1 ∨ e = -1) : -1 ≤ x - y ∧ x - y ≤ 1 := by omega

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Weighted matching inequality. The two maps may land in different cubes. -/
theorem matching (a : I → A) (b : I → B) (ha : Function.Injective a)
    (hb : Function.Injective b) (f : A → R) (g : B → R) (c : R)
    (prod : ∀ i, f (a i) * g (b i) = c) :
    ((Fintype.card I : R) * c) ^ 2 ≤ (∑ x, f x ^ 2) * ∑ y, g y ^ 2 := by
  classical
  have left : ∑ i, f (a i) ^ 2 ≤ ∑ x, f x ^ 2 := by
    rw [← sum_image (s := univ) (g := a) (f := fun x => f x ^ 2) ha.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => sq_nonneg _
  have right : ∑ i, g (b i) ^ 2 ≤ ∑ y, g y ^ 2 := by
    rw [← sum_image (s := univ) (g := b) (f := fun y => g y ^ 2) hb.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => sq_nonneg _
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => f (a i)) (fun i => g (b i))
  simp only [prod, sum_const, card_univ, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul left right (sum_nonneg fun _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem margin :
    2 ^ 253 * 11 ^ 4 < (154095187621958656428822154526901524485 - 40) ^ 2 * 10 ^ 4 := by
  decide

#print axioms packing
#print axioms ternary
#print axioms matching
#print axioms margin

end ProximityGap.McaChordMatching
