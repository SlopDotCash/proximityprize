/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao

Adapted from Verified-zkEVM/ArkLib at 323d1d0e319cc6c43cbceb8ed784dfa7c1c3456f.
-/
module

public import ArkLib.Data.Finset.PairwiseIntersection

@[expose] public section

namespace Finset

/-- **A family of functions with few pairwise agreements takes many values at some point.**

Let `w c`, for `c ∈ T`, be functions on a nonempty finite set `A`, any two of which agree in at
most `k` points of `A`. Then at some `a ∈ A` the family takes at least
`|T| |A| / (|A| + k |T|)` distinct values. -/
theorem exists_card_mul_card_le_card_image_mul {κ α β : Type*} [DecidableEq β] (T : Finset κ)
    {A : Finset α} (hA : A.Nonempty) (w : κ → α → β) {k : ℕ}
    (hw : ∀ c ∈ T, ∀ d ∈ T, c ≠ d → (A.filter fun a ↦ w c a = w d a).card ≤ k) :
    ∃ a ∈ A, T.card * A.card ≤ (T.image fun c ↦ w c a).card * (A.card + k * T.card) := by
  classical
  -- `coll a` counts the ordered pairs of members of `T` that agree at `a`.
  let coll : α → ℕ := fun a ↦ ∑ c ∈ T, (T.filter fun d ↦ w d a = w c a).card
  have hrow : ∀ c ∈ T, ∑ d ∈ T, (A.filter fun a ↦ w d a = w c a).card ≤
      A.card + k * T.card := by
    intro c hc
    rw [← Finset.add_sum_erase T _ hc]
    refine add_le_add (card_filter_le _ _) ?_
    calc
      ∑ d ∈ T.erase c, (A.filter fun a ↦ w d a = w c a).card
          ≤ (T.erase c).card • k := sum_le_card_nsmul _ _ _ fun d hd ↦
            hw d (mem_of_mem_erase hd) c hc (ne_of_mem_erase hd)
      _ ≤ k * T.card := by
        rw [smul_eq_mul, Nat.mul_comm]
        exact Nat.mul_le_mul_left k card_erase_le
  have hsum : ∑ a ∈ A, coll a ≤ T.card * (A.card + k * T.card) := by
    calc
      ∑ a ∈ A, coll a = ∑ c ∈ T, ∑ d ∈ T, (A.filter fun a ↦ w d a = w c a).card := by
        simp only [coll, card_filter]
        rw [sum_comm]
        exact sum_congr rfl fun c _ ↦ sum_comm
      _ ≤ T.card * (A.card + k * T.card) := sum_le_card_nsmul _ _ _ hrow
  -- Some point has at most the average number of agreeing pairs.
  obtain ⟨a, ha, hcoll⟩ : ∃ a ∈ A, coll a * A.card ≤ T.card * (A.card + k * T.card) := by
    apply exists_le_of_sum_le hA
    rw [← sum_mul, sum_const, smul_eq_mul, Nat.mul_comm A.card]
    exact Nat.mul_le_mul_right _ hsum
  refine ⟨a, ha, ?_⟩
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  -- Cauchy--Schwarz over the values taken at `a`.
  have hCS : T.card ^ 2 ≤ (T.image fun c ↦ w c a).card * coll a := by
    have h := sq_sum_le_card_mul_sum_sq (s := T.image fun c ↦ w c a)
      (f := fun z ↦ (T.filter fun d ↦ w d a = z).card)
    rw [← card_eq_sum_card_image] at h
    refine h.trans_eq (congrArg _ ?_)
    simpa only [coll, smul_eq_mul, ← pow_two] using
      (sum_comp (s := T) (fun z ↦ (T.filter fun d ↦ w d a = z).card) fun c ↦ w c a).symm
  refine Nat.le_of_mul_le_mul_left ?_ hT.card_pos
  calc
    T.card * (T.card * A.card) = T.card ^ 2 * A.card := by ring
    _ ≤ (T.image fun c ↦ w c a).card * coll a * A.card := Nat.mul_le_mul_right _ hCS
    _ = (T.image fun c ↦ w c a).card * (coll a * A.card) := by ring
    _ ≤ (T.image fun c ↦ w c a).card * (T.card * (A.card + k * T.card)) :=
      Nat.mul_le_mul_left _ hcoll
    _ = T.card * ((T.image fun c ↦ w c a).card * (A.card + k * T.card)) := by ring

end Finset
