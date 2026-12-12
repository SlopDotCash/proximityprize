/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-!
# Mixed coefficients in a paired hyperplane arrangement

The coefficient of a squarefree product in multiplication by the sum of
the generators is the sum over single erasures. The color argument only
needs a fresh generator and a coefficient group killed by two.
-/

namespace ProximityGap.PaleyPairedArrangement

open Finset

variable {ι F : Type*} [DecidableEq ι] [AddCommMonoid F]

/-- Coefficient of the product by the sum of the degree-one generators. -/
def step (f : Finset ι → F) (S : Finset ι) : F :=
  ∑ i ∈ S, f (S.erase i)

/-- Split the erasure sum according to whether it deletes the new site. -/
theorem step_insert (f : Finset ι → F) (S : Finset ι) (x : ι) (hx : x ∉ S) :
    step f (insert x S) = f S + step (fun T => f (insert x T)) S := by
  unfold step
  rw [sum_insert hx, erase_insert hx]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [erase_insert_of_ne (show x ≠ i by rintro rfl; exact hx hi)]

/-- Two successive multiplications vanish, since the two possible orders
of every pair of erasures have the same coefficient. -/
theorem step_step (two : ∀ z : F, z + z = 0) (f : Finset ι → F) (S : Finset ι) :
    step (step f) S = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [step]
  | @insert x S hx ih =>
    rw [step_insert _ _ _ hx]
    let g (T : Finset ι) := f (insert x T)
    have h : step (fun T => step f (insert x T)) S = step f S + step (step g) S := by
      unfold step
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      exact step_insert f (S.erase i) x (fun he => hx (mem_of_mem_erase he))
    rw [h, ih g, add_zero, two]

/-- For a product S of one color choose an unused index of the opposite
color x. Every replacement of one factor is then mixed if |S| ≥ 2.
Only vanishing of those mixed coefficients is needed. -/
theorem recover (two : ∀ z : F, z + z = 0) (f : Finset ι → F)
    (S : Finset ι) (x : ι) (hx : x ∉ S)
    (mixed : ∀ i ∈ S, step f (insert x (S.erase i)) = 0) :
    step f S = 0 := by
  have h := step_step two f (insert x S)
  have hz : step (fun T => step f (insert x T)) S = 0 := sum_eq_zero mixed
  rw [step_insert _ _ _ hx, hz, add_zero] at h
  exact h

/-- Every one-color coefficient of a closed element vanishes if its
mixed replacements vanish. The replacement index is unused, and at
least two old indices ensure that a witness of the old color remains. -/
theorem one_color {C : Type*} (two : ∀ z : F, z + z = 0) (f : Finset ι → F)
    (color : ι → C) (S : Finset ι) (hS : 2 ≤ S.card) (c : C)
    (hs : ∀ i ∈ S, color i = c) (x : ι) (hx : color x ≠ c)
    (mixed : ∀ i ∈ S, ∀ j ∈ S.erase i, color x ≠ color j →
      step f (insert x (S.erase i)) = 0) :
    step f S = 0 := by
  apply recover two f S x (fun he => hx (hs x he))
  intro i hi
  have hn : (S.erase i).Nonempty := by
    rw [← card_pos, card_erase_of_mem hi]
    omega
  obtain ⟨j, hj⟩ := hn
  apply mixed i hi j hj
  rw [hs j (mem_of_mem_erase hj)]
  exact hx

#print axioms one_color
#print axioms step_insert
#print axioms step_step
#print axioms recover

end ProximityGap.PaleyPairedArrangement
