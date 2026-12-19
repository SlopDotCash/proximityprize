/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat


/-! # Splitting hits across two fibres cannot evade a label count

The two labels of a support are endpoints of an edge. A threshold cut
reduces split allocations to a cover by whole labels. The histogram
calculations for the actual quotient trees are external.
-/

open Finset
namespace ProximityGap.TwoFibreCut

variable {A B : Type*}

private theorem left_sum (S : Finset A) (x : A → ℕ) (g : ℕ) :
    ∑ i ∈ range g, (S.filter fun a => i < x a).card ≤ ∑ a ∈ S, x a := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro a _
  rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), mul_one]
  apply le_trans _ (card_range (x a)).le
  exact card_le_card (fun i hi => mem_range.mpr (mem_filter.mp hi).2)

/-- A cover by at most k labels exists if the total number of sites is
strictly below (k+1) times the gain per support. A zero-weight dummy
endpoint can represent an unavailable fibre. -/
theorem cover (S : Finset A) (T : Finset B) (x : A → ℕ) (y : B → ℕ)
    (g k : ℕ) (budget : (∑ a ∈ S, x a) + (∑ b ∈ T, y b) < (k+1)*g) :
    ∃ L ⊆ S, ∃ R ⊆ T, L.card + R.card ≤ k ∧
      ∀ a ∈ S, ∀ b ∈ T, g ≤ x a + y b → a ∈ L ∨ b ∈ R := by
  let l (i : ℕ) := S.filter fun a => i < x a
  let r (i : ℕ) := T.filter fun b => i < y b
  have rev : ∑ i ∈ range g, (r (g-1-i)).card = ∑ i ∈ range g, (r i).card := by
    refine sum_bij' (fun i _ => g-1-i) (fun i _ => g-1-i) ?_ ?_ ?_ ?_ ?_
    all_goals intro i hi; simp only [mem_range] at hi ⊢
    all_goals first | rfl | omega
  have pick : ∃ i ∈ range g, (l i).card + (r (g-1-i)).card ≤ k := by
    by_contra! h
    have le : ∑ _i ∈ range g, (k+1) ≤
        ∑ i ∈ range g, ((l i).card + (r (g-1-i)).card) :=
      sum_le_sum (fun i hi => h i hi)
    rw [sum_const_nat (m := k+1) (by intros; rfl), card_range, mul_comm,
      sum_add_distrib, rev] at le
    exact (not_lt_of_ge (le.trans (Nat.add_le_add (left_sum S x g) (left_sum T y g)))) budget
  obtain ⟨i,hi,h⟩ := pick
  refine ⟨l i, filter_subset _ _, r (g-1-i), filter_subset _ _, h, ?_⟩
  rw [mem_range] at hi
  intro a ha b hb hab
  simp only [l, r, mem_filter, ha, hb, true_and]
  omega

#print axioms cover
end ProximityGap.TwoFibreCut
