/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Packing with different exceptional labels in each projection

For each pair of distinct messages, some projection separates them.
Each projection admits its own set of at most e exceptional labels.
The proof works even if every projection has collisions.
-/

set_option autoImplicit false

namespace ProximityGap.ListSelectivePacking
open Finset

/-- A coordinate can be chosen afresh at any node. A projected
symbol here means the entire projected message polynomial. -/
def Separates {I X : Type*} [DecidableEq X] (A : Type*) (hits : I → Finset X) (e k : ℕ) : Prop :=
  ∀ i j : I, i ≠ j → ∃ (g : I → A) (hole : Finset X) (good : A → Finset X),
    g i ≠ g j ∧ hole.card ≤ e ∧
    (∀ u, hits u ⊆ good (g u) ∪ hole) ∧
    ∀ a b : A, ∀ s : Finset X, s ⊆ good a → s ⊆ good b → s.card = k → a = b

/-- Branch on one distinguishing projection, pack its distinct values
using k-subsets, then repeat within each fibre of the projection. -/
theorem packing {I X A : Type*} [DecidableEq X]
    (words : Finset I) (sites : Finset X) (hits : I → Finset X)
    (e k t : ℕ) (enough : e ≤ t) (sep : Separates A hits e k)
    (large : ∀ i ∈ words, t ≤ (hits i).card)
    (inside : ∀ i ∈ words, hits i ⊆ sites) :
    words.card * (t-e).choose k ≤ (sites.card-e).choose k := by
  classical
  induction words using Finset.strongInductionOn generalizing sites with
  | _ words ih =>
    rcases words.eq_empty_or_nonempty with empty|nonempty
    · simp [empty]
    obtain ⟨i,hi⟩ := nonempty
    have size := (large i hi).trans (card_le_card (inside i hi))
    by_cases h : ∀ j ∈ words, j = i
    · have single : words = {i} := by
        ext j
        exact ⟨fun hj => mem_singleton.mpr (h j hj), fun hj => (mem_singleton.mp hj).symm ▸ hi⟩
      rw [single, card_singleton, one_mul]
      exact Nat.choose_le_choose _ (by omega)
    push Not at h
    obtain ⟨j,hj,ne⟩ := h
    obtain ⟨g,hole,good,diff,small,cover,uniq⟩ := sep j i ne
    obtain ⟨bad,includeHole,sub,badCard⟩ :=
      exists_subsuperset_card_eq (inter_subset_right : hole ∩ sites ⊆ sites)
        ((card_le_card inter_subset_left).trans small) (enough.trans size)
    let choices := words.image g
    let fiber := fun a => words.filter fun u => g u = a
    let kept := sites \ bad
    let C := fun a => good a ∩ kept
    let shadows := fun a => powersetCard k (C a)
    have grouped : ∑ a ∈ choices, (fiber a).card = words.card := by
      dsimp only [fiber]
      refine (sum_card_fiberwise_eq_card_filter words choices g).trans ?_
      exact congrArg card (filter_true_of_mem fun u hu => mem_image_of_mem g hu)
    have step : ∀ a ∈ choices, (fiber a).card * (t-e).choose k ≤ (shadows a).card := by
      intro a _
      have incl : fiber a ⊆ words := filter_subset _ _
      have strict : fiber a ⊂ words := by
        refine ⟨incl, fun hsub => diff ?_⟩
        exact (mem_filter.mp (hsub hj)).2.trans (mem_filter.mp (hsub hi)).2.symm
      have next : ∀ u ∈ fiber a, hits u ⊆ C a ∪ bad := by
        intro u hu x hx
        have mem := inside u (incl hu) hx
        by_cases bx : x ∈ bad
        · exact mem_union_right _ bx
        apply mem_union_left
        refine mem_inter.mpr ⟨?_, mem_sdiff.mpr ⟨mem, bx⟩⟩
        rw [← (mem_filter.mp hu).2]
        exact (mem_union.mp (cover u hx)).resolve_right
          fun badx => bx (includeHole (mem_inter.mpr ⟨badx, mem⟩))
      have recBound := ih (fiber a) strict (C a ∪ bad)
        (fun u hu => large u (incl hu)) next
      have sz := card_union_le (C a) bad
      dsimp only [shadows]
      rw [card_powersetCard]
      exact recBound.trans (Nat.choose_le_choose _ (by omega))
    have disj : (choices : Set A).PairwiseDisjoint shadows := by
      intro a _ b _ hab
      refine disjoint_left.mpr fun s ha hb => hab ?_
      obtain ⟨incl,eq⟩ := mem_powersetCard.mp ha
      exact uniq a b s (incl.trans inter_subset_left)
        ((mem_powersetCard.mp hb).1.trans inter_subset_left) eq
    have subsh : choices.biUnion shadows ⊆ powersetCard k kept := by
      intro s hs
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hs
      exact powersetCard_mono (inter_subset_right : good a ∩ kept ⊆ kept) ha
    calc
      _ = ∑ a ∈ choices, (fiber a).card * (t-e).choose k := by rw [← sum_mul, grouped]
      _ ≤ ∑ a ∈ choices, (shadows a).card := sum_le_sum step
      _ = (choices.biUnion shadows).card := (card_biUnion disj).symm
      _ ≤ (powersetCard k kept).card := card_le_card subsh
      _ = _ := by rw [card_powersetCard, show kept.card = sites.card-e by
                    dsimp only [kept]; have := card_sdiff_add_card_eq_card sub; omega]

/-- The numerical threshold for an arbitrary single exceptional label
per projected row in the 35-label problem. -/
theorem thirty_five {I X A : Type*} [DecidableEq X]
    (words : Finset I) (sites : Finset X) (hits : I → Finset X)
    (sep : Separates A hits 1 32) (n : sites.card = 256)
    (large : ∀ i ∈ words, 35 ≤ (hits i).card)
    (inside : ∀ i ∈ words, hits i ⊆ sites) :
    5 * words.card < 3 * 154095187621958656428822154526901524485 := by
  have h := packing words sites hits 1 32 35 (by decide) sep large inside
  rw [n] at h
  have num : 5 * (256-1 : ℕ).choose 32 <
      3 * 154095187621958656428822154526901524485 * (35-1 : ℕ).choose 32 := by
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]
  exact Nat.lt_of_mul_lt_mul_right (calc
    5 * words.card * (35-1 : ℕ).choose 32 = 5 * (words.card * (35-1 : ℕ).choose 32) :=
      Nat.mul_assoc _ _ _
    _ ≤ 5 * (256-1 : ℕ).choose 32 := Nat.mul_le_mul_left _ h
    _ < _ := num)

#print axioms packing
#print axioms thirty_five

end ProximityGap.ListSelectivePacking
