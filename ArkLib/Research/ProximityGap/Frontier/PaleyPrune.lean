/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! # Pruning a neighborhood with few unpopular differences -/

namespace ProximityGap.PaleyPopular

/-- Discard vertices with more than a quarter of their differences outside
the prescribed set. Each retained pair has at least half the original
neighborhood available as common intermediates. -/
theorem prune {K : Type*} [AddCommGroup K] [DecidableEq K] (S P : Finset K)
    (hS : 0 < S.card)
    (hbad : 25 * (∑ x ∈ S, (S.filter fun z => x - z ∉ P).card) ≤ S.card ^ 2) :
    ∃ C ⊆ S, 4 * S.card ≤ 5 * C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, ∃ A : Finset K, S.card ≤ 2 * A.card ∧
        ∀ z ∈ A, x - z ∈ P ∧ y - z ∈ P := by
  let bad (x : K) := S.filter fun z => x - z ∉ P
  let D := S.filter fun x => S.card < 4 * (bad x).card
  have hDS : D ⊆ S := Finset.filter_subset _ _
  have hcount : D.card * S.card ≤ 4 * ∑ x ∈ S, (bad x).card := by
    calc
      D.card * S.card = ∑ _x ∈ D, S.card := by simp
      _ ≤ ∑ x ∈ D, 4 * (bad x).card := by
        refine Finset.sum_le_sum fun x hx => ?_
        exact (Finset.mem_filter.mp hx).2.le
      _ = 4 * ∑ x ∈ D, (bad x).card := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ∑ x ∈ S, (bad x).card :=
        Nat.mul_le_mul_left 4 (Finset.sum_le_sum_of_subset hDS)
  have hsmall : 5 * D.card ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ hS
    rw [Nat.mul_assoc]
    rw [pow_two] at hbad
    change 25 * (∑ x ∈ S, (bad x).card) ≤ S.card * S.card at hbad
    omega
  have hgood (x : K) (hx : x ∈ S \ D) : 4 * (bad x).card ≤ S.card := by
    obtain ⟨hxs, hxd⟩ := Finset.mem_sdiff.mp hx
    exact le_of_not_gt fun h => hxd (Finset.mem_filter.mpr ⟨hxs, h⟩)
  refine ⟨S \ D, Finset.sdiff_subset, ?_, ?_⟩
  · have hcard := Finset.card_sdiff_add_card_eq_card hDS
    omega
  · intro x hx y hy
    refine ⟨S \ (bad x ∪ bad y), ?_, ?_⟩
    · have hcover : S.card ≤ (S \ (bad x ∪ bad y)).card + (bad x ∪ bad y).card :=
        Finset.card_le_card_sdiff_add_card
      have hunion := Finset.card_union_le (bad x) (bad y)
      have hx' := hgood x hx
      have hy' := hgood y hy
      omega
    · intro z hz
      obtain ⟨hzS, hzU⟩ := Finset.mem_sdiff.mp hz
      constructor
      · by_contra h
        exact hzU (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hzS, h⟩)))
      · by_contra h
        exact hzU (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hzS, h⟩)))

#print axioms prune

end ProximityGap.PaleyPopular
