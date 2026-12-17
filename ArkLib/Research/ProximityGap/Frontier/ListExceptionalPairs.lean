/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# How a large modular fibre charges pairs of distinct algebraic values

Every exceptional prime has many pairs in one fibre which are separated
before reduction. Counting with arbitrary finite indices for the reduction
maps allows one to retain every choice of primitive dyadic generator.
-/

set_option autoImplicit false
namespace ProximityGap.ListExceptionalPairs
open Finset

variable {I J R : Type*}

/-- A ball of size at least L with at most C elements of each exact
label contains at least L (L - C) ordered pairs with distinct labels. -/
theorem separated_pairs [DecidableEq R] (A : Finset I) (v : I → R) (L C : ℕ)
    (large : L ≤ A.card)
    (thin : ∀ x ∈ A, (A.filter fun y => v x = v y).card ≤ C) :
    L * (L - C) ≤ ∑ x ∈ A, ∑ y ∈ A, if v x = v y then 0 else 1 := by
  calc
    _ ≤ A.card * (L - C) := Nat.mul_le_mul_right _ large
    _ = ∑ _x ∈ A, (L - C) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro x hx
      have h := thin x hx
      have split := card_filter_add_card_filter_not (s := A) (fun y => v x = v y)
      have eq : (∑ y ∈ A, if v x = v y then 0 else 1 : ℕ) =
          (A.filter fun y => ¬v x = v y).card := by
        rw [show (A.filter fun y => ¬v x = v y).card =
           (∑ y ∈ A, if ¬v x = v y then 1 else 0 : ℕ) by
             rw [← sum_filter]; simp]
        apply sum_congr rfl
        intro y _
        by_cases e : v x = v y <;> simp [e]
      rw [eq]
      omega

/-- For each pair of unequal labels, count how many samples can identify
them. The conclusion only uses a total incidence budget over all pairs. -/
theorem incidence [DecidableEq R] [DecidableEq I] (S : Finset I) (P : Finset J)
    (v : I → R) (A : J → Finset I) (L C M : ℕ)
    (inside : ∀ j ∈ P, A j ⊆ S)
    (large : ∀ j ∈ P, L ≤ (A j).card)
    (thin : ∀ x ∈ S, (S.filter fun y => v x = v y).card ≤ C)
    (budget : ∑ x ∈ S, ∑ y ∈ S, ∑ j ∈ P,
      (if x ∈ A j ∧ y ∈ A j ∧ v x ≠ v y then 1 else 0 : ℕ) ≤ M) :
    P.card * (L * (L - C)) ≤ M := by
  classical
  let f (j : J) (x y : I) : ℕ :=
    if x ∈ A j ∧ y ∈ A j ∧ v x ≠ v y then 1 else 0
  calc
    _ = ∑ _j ∈ P, L * (L - C) := by simp
    _ ≤ ∑ j ∈ P, ∑ x ∈ S, ∑ y ∈ S, f j x y := by
      apply sum_le_sum
      intro j hj
      have sub := inside j hj
      have cap : ∀ x ∈ A j, ((A j).filter fun y => v x = v y).card ≤ C :=
        fun x hx => (card_le_card (filter_subset_filter _ sub)).trans (thin x (sub hx))
      refine (separated_pairs (A j) v L C (large j hj) cap).trans ?_
      refine le_trans ?_ (sum_le_sum_of_subset sub)
      apply sum_le_sum
      intro x hx
      refine le_trans ?_ (sum_le_sum_of_subset sub)
      apply sum_le_sum
      intro y hy
      by_cases e : v x = v y <;> simp [f, hx, hy, e]
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ j ∈ P, f j x y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
    _ ≤ M := budget

/-- Two complementary buckets can be paired in different ways at different
reductions. Averaging their energies first controls the entire population. -/
theorem complementary_bound (P : Finset J) (sizes : Finset I) (labels : Finset R)
    (A B : I → J → R → ℕ) (cost : I → ℕ) (L : ℕ)
    (large : ∀ j ∈ P, L ≤ ∑ i ∈ sizes, ∑ r ∈ labels, A i j r * B i j r)
    (energy : ∀ i ∈ sizes,
      (∑ j ∈ P, ∑ r ∈ labels, A i j r ^ 2) *
      (∑ j ∈ P, ∑ r ∈ labels, B i j r ^ 2) ≤ cost i ^ 2) :
    P.card * L ≤ ∑ i ∈ sizes, cost i := by
  calc
    _ = ∑ _j ∈ P, L := by simp
    _ ≤ ∑ j ∈ P, ∑ i ∈ sizes, ∑ r ∈ labels, A i j r * B i j r :=
      sum_le_sum large
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      have cs := sum_mul_sq_le_sq_mul_sq (P ×ˢ labels)
        (fun p => A i p.1 p.2) (fun p => B i p.1 p.2)
      simp only [sum_product] at cs
      exact le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (Nat.zero_le _)
        (cs.trans (energy i hi))

#print axioms complementary_bound
#print axioms separated_pairs
#print axioms incidence
end ProximityGap.ListExceptionalPairs
