/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hitting short relations and pruning the multiplication graph

A sparse incidence hypothesis on every restriction suffices to delete
linearly many edges meeting all witnesses. For the remaining colors,
excess representations force a subgraph with large degrees on both sides.
-/

namespace ProximityGap.PaleyRelationDeletion

open Finset

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- A uniform local degree bound for witnesses supported on each induced
set of sites gives a global hitting set. Only edges appearing in an
entire surviving witness are charged when a site is removed. -/
theorem delete (W : Finset (Finset (α × α))) (U : Finset α) (D : ℕ)
    (hne : ∀ w ∈ W, w.Nonempty)
    (hs : ∀ T ⊆ U, T.Nonempty → ∃ x ∈ T, ∃ E : Finset (α × α), E.card ≤ D ∧
      ∀ w ∈ W, w ⊆ T ×ˢ T → ∀ e ∈ w, e.1 = x ∨ e.2 = x → e ∈ E) :
    ∃ S : Finset (α × α), S.card ≤ U.card * D ∧
      ∀ w ∈ W, w ⊆ U ×ˢ U → ∃ e ∈ w, e ∈ S := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨x, hx, E, he, hE⟩ := hs U (Subset.refl U) hu
      obtain ⟨S, hS, hit⟩ := ih (U.erase x) (erase_ssubset hx)
        (fun T hT => hs T (hT.trans (erase_subset _ _)))
      refine ⟨S ∪ E, (card_union_le _ _).trans ?_, ?_⟩
      · have hn := Nat.add_le_add hS he
        rwa [← Nat.succ_mul, Nat.succ_eq_add_one, card_erase_add_one hx] at hn
      intro w hw hwU
      by_cases h : w ⊆ U.erase x ×ˢ U.erase x
      · obtain ⟨e, hew, hes⟩ := hit w hw h
        exact ⟨e, hew, mem_union_left _ hes⟩
      obtain ⟨e, hew, hn⟩ := not_subset.mp h
      obtain ⟨h₁, h₂⟩ := mem_product.mp (hwU hew)
      have hx' : e.1 = x ∨ e.2 = x := by
        by_contra! hne'
        exact hn (mem_product.mpr
          ⟨mem_erase.mpr ⟨hne'.1, h₁⟩, mem_erase.mpr ⟨hne'.2, h₂⟩⟩)
      exact ⟨e, hew, mem_union_right _ (hE w hw hwU e hew hx')⟩
    · refine ⟨∅, by simp, ?_⟩
      intro w hw h
      obtain ⟨e, he⟩ := hne w hw
      exact (hu ⟨e.1, (mem_product.mp (h he)).1⟩).elim

/-- Exceeding the two vertex budgets forces simultaneous minimum degrees.
The indices are incidences so parallel edges are allowed. -/
theorem prune (I : Finset α) (l : α → β) (r : α → γ) (L J : ℕ)
    (h : (I.image l).card * L + (I.image r).card * J < I.card) :
    ∃ S ⊆ I, S.Nonempty ∧
      (∀ x ∈ S.image l, L < (S.filter fun e => l e = x).card) ∧
      ∀ y ∈ S.image r, J < (S.filter fun e => r e = y).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    by_cases hL : ∀ x ∈ I.image l, L < (I.filter fun e => l e = x).card
    · by_cases hJ : ∀ y ∈ I.image r, J < (I.filter fun e => r e = y).card
      · exact ⟨I, Subset.refl _, card_pos.mp (by omega), hL, hJ⟩
      push Not at hJ
      obtain ⟨y, hy, hd⟩ := hJ
      let S := I.filter fun e => ¬ r e = y
      have hs : S ⊆ I := filter_subset _ _
      have hy' : S.image r ⊆ (I.image r).erase y := by
        intro z hz
        obtain ⟨e, he, rfl⟩ := mem_image.mp hz
        exact mem_erase.mpr ⟨(mem_filter.mp he).2, mem_image_of_mem _ (hs he)⟩
      have hss : S ⊂ I := by
        refine ⟨hs, fun h' => ?_⟩
        exact (notMem_erase _ _) (hy' (image_mono r h' hy))
      have h₁ := Nat.mul_le_mul_right L (card_le_card (image_mono (f := l) hs))
      have h₂ := Nat.mul_le_mul_right J (card_le_card hy')
      have h₃ := congrArg (fun n => n * J) (card_erase_add_one hy)
      rw [Nat.add_mul, one_mul] at h₃
      have h₄ : (I.filter fun e => r e = y).card + S.card = I.card :=
        card_filter_add_card_filter_not _
      obtain ⟨T, ht, ht'⟩ := ih S hss (by omega)
      exact ⟨T, ht.trans hs, ht'⟩
    push Not at hL
    obtain ⟨x, hx, hd⟩ := hL
    let S := I.filter fun e => ¬ l e = x
    have hs : S ⊆ I := filter_subset _ _
    have hx' : S.image l ⊆ (I.image l).erase x := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨(mem_filter.mp he).2, mem_image_of_mem _ (hs he)⟩
    have hss : S ⊂ I := by
      refine ⟨hs, fun h' => ?_⟩
      exact (notMem_erase _ _) (hx' (image_mono l h' hx))
    have h₁ := Nat.mul_le_mul_right J (card_le_card (image_mono (f := r) hs))
    have h₂ := Nat.mul_le_mul_right L (card_le_card hx')
    have h₃ := congrArg (fun n => n * L) (card_erase_add_one hx)
    rw [Nat.add_mul, one_mul] at h₃
    have h₄ : (I.filter fun e => l e = x).card + S.card = I.card :=
      card_filter_add_card_filter_not _
    obtain ⟨T, ht, ht'⟩ := ih S hss (by omega)
    exact ⟨T, ht.trans hs, ht'⟩

/-- Joining equal length blocks at a stationary midpoint. With the same
success probabilities backwards and forwards, the average success for
a double block is at least the square of that for a single block. -/
theorem double_block (s : Finset α) (p q : α → ℝ) (hp : ∀ x ∈ s, 0 ≤ p x)
    (hn : ∑ x ∈ s, p x = 1) :
    (∑ x ∈ s, p x * q x) ^ 2 ≤ ∑ x ∈ s, p x * q x ^ 2 := by
  let a := ∑ x ∈ s, p x * q x
  have h : ∑ x ∈ s, (2 * a * (p x * q x) - a ^ 2 * p x) ≤
      ∑ x ∈ s, p x * q x ^ 2 := by
    apply sum_le_sum
    intro x hx
    nlinarith [mul_nonneg (hp x hx) (sq_nonneg (q x - a))]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hn] at h
  change a ^ 2 ≤ _
  change 2 * a * a - a ^ 2 * 1 ≤ _ at h
  linarith

#print axioms double_block
#print axioms delete
#print axioms prune

end ProximityGap.PaleyRelationDeletion
