/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod

/-!
# Column counts for the exchange argument

Choose the part of the column inside a distinguished set and the part
outside independently. Specialize once to a marked set and once to the
even sites. The bounds on changes of parity counts are purely set-theoretic.
-/

namespace ProximityGap.ExchangeSubsets

open Finset

variable {α : Type*} [DecidableEq α] {G A U P : Finset α} {q d h t : ℕ}

/-- Count q-subsets with a prescribed intersection with A. -/
theorem count (ha : A ⊆ G) (hd : d ≤ q) :
    ((G.powersetCard q).filter fun V => (A ∩ V).card = d).card =
      A.card.choose d * (G.card - A.card).choose (q - d) := by
  let pairs := (A.powersetCard d) ×ˢ ((G \ A).powersetCard (q - d))
  have size : pairs.card = A.card.choose d * (G.card - A.card).choose (q - d) := by
    unfold pairs
    rw [card_product, card_powersetCard, card_powersetCard,
      card_sdiff_of_subset ha]
  rw [← size]
  refine card_bij (fun V _ => (A ∩ V, V \ A)) ?_ ?_ ?_
  · intro V hV
    obtain ⟨hV, he⟩ := mem_filter.mp hV
    obtain ⟨hsub, hv⟩ := mem_powersetCard.mp hV
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, he⟩,
      mem_powersetCard.mpr ⟨?_, ?_⟩⟩
    · exact fun x hx => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    · change (V \ A).card = q - d
      rw [card_sdiff, he, hv]
  · intro V _ W _ he
    have := congrArg (fun p : Finset α × Finset α => p.2 ∪ p.1) he
    simpa only [inter_comm A, sdiff_union_inter] using this
  · rintro ⟨X, Y⟩ hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    obtain ⟨xA, cx⟩ := mem_powersetCard.mp hx
    obtain ⟨yG, cy⟩ := mem_powersetCard.mp hy
    have dis : Disjoint X Y := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (yG hy)).2 (xA hx)
    have sub : X ∪ Y ⊆ G :=
      union_subset (Subset.trans xA ha) (fun _ hy => (mem_sdiff.mp (yG hy)).1)
    have inside : A ∩ (X ∪ Y) = X := by
      ext u
      simp only [mem_inter, mem_union]
      exact ⟨fun ⟨ua, hu⟩ => hu.resolve_right (fun y => (mem_sdiff.mp (yG y)).2 ua),
        fun x => ⟨xA x, .inl x⟩⟩
    have outside : (X ∪ Y) \ A = Y := by
      ext u
      simp only [mem_sdiff, mem_union]
      exact ⟨fun ⟨hu, ua⟩ => hu.resolve_left (fun x => ua (xA x)),
        fun y => ⟨.inr y, (mem_sdiff.mp (yG y)).2⟩⟩
    refine ⟨X ∪ Y, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub, ?_⟩, ?_⟩, ?_⟩
    · rw [card_union_of_disjoint dis, cx, cy, Nat.add_sub_of_le hd]
    · rw [inside, cx]
    · exact Prod.ext inside outside

/-- Occupation means missing either one mark or none. -/
theorem occupancy (ha : A ⊆ G) (ht : 1 ≤ t) (ca : A.card = t) :
    ((G.powersetCard (t + 1)).filter fun V => t - 1 ≤ (A ∩ V).card).card =
      (G.card - t) + t * ((G.card - t) * (G.card - t - 1) / 2) := by
  let f := fun d => (G.powersetCard (t + 1)).filter fun V => (A ∩ V).card = d
  have eq : ((G.powersetCard (t + 1)).filter fun V => t - 1 ≤ (A ∩ V).card) =
      f t ∪ f (t - 1) := by
    ext V
    have hle : (A ∩ V).card ≤ A.card := card_le_card inter_subset_left
    simp only [f, mem_union, mem_filter]
    rw [← and_or_left]
    exact and_congr_right fun _ => by omega
  have dis : Disjoint (f t) (f (t - 1)) := by
    refine disjoint_left.mpr fun V h1 h2 => ?_
    have e := (mem_filter.mp h1).2
    have e' := (mem_filter.mp h2).2
    omega
  rw [eq, card_union_of_disjoint dis]
  unfold f
  rw [count ha (Nat.le_succ t), count ha (show t - 1 ≤ t + 1 by omega), ca,
    Nat.choose_self, Nat.choose_symm ht, Nat.choose_one_right, show t + 1 - t = 1 by omega,
    Nat.choose_one_right, one_mul, show t + 1 - (t - 1) = 2 by omega, Nat.choose_two_right]

/-- Column histogram according to the number of even sites left out. -/
theorem histogram (hp : P ⊆ G) (cg : G.card = 2 * h) (cp : P.card = h) (hj : d < h - 2) :
    ((G.powersetCard (h + 3)).filter fun V => (P \ V).card = d).card =
      h.choose d * h.choose (h - 3 - d) := by
  have eq : ((G.powersetCard (h + 3)).filter fun V => (P \ V).card = d) =
      ((G.powersetCard (h + 3)).filter fun V => (P ∩ V).card = h - d) := by
    ext V
    have le : (P ∩ V).card ≤ P.card := card_le_card inter_subset_left
    simp only [mem_filter, card_sdiff, inter_comm V P, cp]
    exact and_congr_right fun _ => by omega
  rw [eq, count hp (by omega), cp, cg, show 2 * h - h = h by omega,
    Nat.choose_symm (show d ≤ h by omega),
    Nat.choose_symm_of_eq_add (show h = h + 3 - (h - d) + (h - 3 - d) by omega)]

theorem diff_le (P A U : Finset α) :
    (P \ A).card ≤ (P \ U).card + (U \ A).card := by
  have sub : P \ A ⊆ (P \ U) ∪ (U \ A) := by
    intro x hx
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h, hn⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hp, h⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

/-- The admissible parity counts of members in a column with j omitted even sites
range from j - 1 to j + 2. -/
theorem shift (P : Finset α) (ca : A.card = t) (cu : U.card = t + 1)
    (hit : t - 1 ≤ (A ∩ U).card) :
    (P \ U).card ≤ (P \ A).card + 1 ∧ (P \ A).card ≤ (P \ U).card + 2 := by
  have x := diff_le P A U
  have y := diff_le P U A
  rw [card_sdiff (s := A) (t := U)] at x
  rw [card_sdiff (s := U) (t := A), inter_comm U A] at y
  omega

#print axioms count
#print axioms occupancy
#print axioms histogram
#print axioms shift

end ProximityGap.ExchangeSubsets
