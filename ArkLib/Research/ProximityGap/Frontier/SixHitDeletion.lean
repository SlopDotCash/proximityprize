/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Deletion steps for the six-agreement cubic calculation

Mark six hits of each word. A family of 22 words gives successively 14, nine
and six complete blocks. The last six cover between 11 and 13 coordinates.
The finite search on the remaining configurations is external to Lean.
-/

set_option autoImplicit false
open Finset
namespace ProximityGap.SixHitDeletion
variable {I J : Type}

private theorem step (D : Finset I) (A : Finset J) (S : J → Finset I) (b : ℕ)
    (positive : D.Nonempty) (shape : ∀ j ∈ A, S j ⊆ D ∧ (S j).card = 6)
    (enough : D.card * (b - 1) < A.card * (D.card - 6)) :
    ∃ E ⊆ D, ∃ B ⊆ A, E.card = D.card - 1 ∧ B.card = b ∧
      ∀ j ∈ B, S j ⊆ E ∧ (S j).card = 6 := by
  classical
  let keep (i : I) := A.filter fun j => i ∉ S j
  have h (j : J) (hj : j ∈ A) :
      (D.filter fun i => i ∉ S j).card = D.card - 6 := by
    have he : (D.filter fun i => i ∉ S j) = D \ S j := by ext; simp
    rw [he, card_sdiff_of_subset (shape j hj).1, (shape j hj).2]
  have total : ∑ i ∈ D, (keep i).card = A.card * (D.card - 6) := by
    calc
      _ = ∑ j ∈ A, (D.filter fun i => i ∉ S j).card := by
        simp only [keep, card_filter]
        rw [sum_comm]
      _ = ∑ _j ∈ A, (D.card - 6) := sum_congr rfl h
      _ = _ := by simp
  obtain ⟨x,hx,largest⟩ := D.exists_max_image (fun i => (keep i).card) positive
  have lower : b ≤ (keep x).card := by
    by_contra! fail
    apply (Nat.not_le_of_lt enough)
    rw [← total]
    simpa using sum_le_sum (s := D) (f := fun i => (keep i).card)
      (g := fun _ => b - 1) (fun i hi => (largest i hi).trans (by omega))
  obtain ⟨B,hB,cB⟩ := exists_subset_card_eq lower
  refine ⟨D.erase x, erase_subset _ _, B, hB.trans (filter_subset _ _),
    card_erase_of_mem hx, cB, ?_⟩
  intro j hj
  obtain ⟨hjA,hjx⟩ := mem_filter.mp (hB hj)
  refine ⟨?_, (shape j hjA).2⟩
  intro i hi
  refine mem_erase.mpr ⟨?_, (shape j hjA).1 hi⟩
  exact fun hix => hjx (hix ▸ hi)

/-- Three judicious single deletions preserve at least 6 of the original 22 blocks. -/
theorem three_deletions (D : Finset I) (A : Finset J) (S : J → Finset I)
    (d : D.card = 16) (a : A.card = 22)
    (shape : ∀ j ∈ A, S j ⊆ D ∧ (S j).card = 6) :
    ∃ E ⊆ D, ∃ B ⊆ A, ∃ F ⊆ E, ∃ C ⊆ B, ∃ G ⊆ F, ∃ K ⊆ C,
      E.card = 15 ∧ B.card = 14 ∧ F.card = 14 ∧ C.card = 9 ∧ G.card = 13 ∧ K.card = 6 ∧
      (∀ j ∈ B, S j ⊆ E ∧ (S j).card = 6) ∧
      (∀ j ∈ C, S j ⊆ F ∧ (S j).card = 6) ∧
      (∀ j ∈ K, S j ⊆ G ∧ (S j).card = 6) := by
  obtain ⟨E,hE,B,hB,e,b,h⟩ :=
    step D A S 14 (card_pos.mp (by omega)) shape (by rw [d, a]; decide)
  rw [d] at e
  have e' : E.card = 15 := e
  obtain ⟨F,hF,C,hC,f,c,g⟩ :=
    step E B S 9 (card_pos.mp (by omega)) h (by rw [e', b]; decide)
  rw [e'] at f
  have f' : F.card = 14 := f
  obtain ⟨G,hG,K,hK,u,k,w⟩ :=
    step F C S 6 (card_pos.mp (by omega)) g (by rw [f', c]; decide)
  rw [f'] at u
  exact ⟨E,hE,B,hB,F,hF,C,hC,G,hG,K,hK,e',b,f',c,u,k,h,g,w⟩

/-- Six blocks of size six meeting pairwise in at most three places
cannot fit on ten sites. Count the first two moments of the site degrees. -/
theorem eleven [DecidableEq I] (D : Finset I) (A : Finset J) (S : J → Finset I)
    (a : A.card = 6) (shape : ∀ j ∈ A, S j ⊆ D ∧ (S j).card = 6)
    (overlap : ∀ j ∈ A, ∀ l ∈ A, j ≠ l → (S j ∩ S l).card ≤ 3) :
    11 ≤ D.card := by
  classical
  let d (i : I) := (A.filter fun j => i ∈ S j).card
  have he (j : J) (hj : j ∈ A) : (D.filter fun i => i ∈ S j) = S j := by
    ext i
    exact mem_filter.trans ⟨And.right, fun hi => ⟨(shape j hj).1 hi,hi⟩⟩
  have mass : ∑ i ∈ D, d i = 36 := by
    calc
      _ = ∑ j ∈ A, (D.filter fun i => i ∈ S j).card := by
        simp only [d, card_filter]
        rw [sum_comm]
      _ = ∑ _j ∈ A, 6 := by
        apply sum_congr rfl
        intro j hj
        rw [he j hj, (shape j hj).2]
      _ = _ := by simp [a]
  have localSum (j : J) (hj : j ∈ A) : ∑ i ∈ S j, d i ≤ 21 := by
    calc
      _ = ∑ l ∈ A, (S j ∩ S l).card := by
        rw [show (∑ l ∈ A, (S j ∩ S l).card) =
          ∑ l ∈ A, ((S j).filter fun i => i ∈ S l).card by
            apply sum_congr rfl
            intro l _
            rfl]
        simp only [d, card_filter]
        rw [sum_comm]
      _ ≤ ∑ l ∈ A, (3 + if l = j then 3 else 0) := by
        apply sum_le_sum
        intro l hl
        by_cases h : l = j
        · subst l
          simp [(shape j hj).2]
        · simpa [h] using overlap j hj l hl (Ne.symm h)
      _ = _ := by simp [sum_add_distrib, hj, a]
  have energy : (∑ i ∈ D, d i ^ 2) ≤ 126 := by
    calc
      _ = ∑ j ∈ A, ∑ i ∈ S j, d i := by
        calc
          _ = ∑ i ∈ D, ∑ j ∈ A, if i ∈ S j then d i else 0 := by
            apply sum_congr rfl
            intro i _
            rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.cast_id, sq]
          _ = _ := by
            rw [sum_comm]
            apply sum_congr rfl
            intro j hj
            rw [← sum_filter, he j hj]
      _ ≤ ∑ _j ∈ A, 21 := sum_le_sum localSum
      _ = _ := by simp [a]
  have each (i : I) (_ : i ∈ D) : 7 * d i ≤ d i ^ 2 + 12 := by
    have h : d i ≤ 3 ∨ 4 ≤ d i := by omega
    rcases h with h | h <;> nlinarith
  have hi := sum_le_sum each
  rw [← mul_sum, mass, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] at hi
  omega

#print axioms three_deletions
#print axioms eleven
end ProximityGap.SixHitDeletion
