/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
# Power sums in the local calculation for restricted lists

If every power sum past s vanishes, a product of power sums of total
weight greater than s times the number of roots also vanishes. The
coefficient ring may have zero divisors. The proof groups assignments
by equalities of root indices, without dividing by any factorials.
-/

namespace ProximityGap.PaleyPowerLists

open Finset

variable {R α ι : Type*} [CommRing R]

/-- Sum over a finite union of principal lower sets. The sets are allowed
to have several equivalent generators. -/
private theorem sum_closed [Fintype α] (c : α → Finset α) (f : α → R)
    (order : ∀ x y, y ∈ c x ↔ c y ⊆ c x)
    (zero : ∀ x, ∑ y ∈ c x, f y = 0) : ∑ y, f y = 0 := by
  classical
  suffices h : ∀ S : Finset α, (∀ x ∈ S, c x ⊆ S) → ∑ y ∈ S, f y = 0 from
    h univ fun _ _ => subset_univ _
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hs
    rcases S.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨x, hx, hmax⟩ := S.exists_max_image (fun x => (c x).card) h
    have hx' := hs x hx
    by_cases he : c x = S
    · rw [← he, zero]
    let T := S.filter fun y => c y ≠ c x
    have hT : T ⊂ S := by
      refine ⟨filter_subset _ _, fun hsub => ?_⟩
      exact (mem_filter.mp (hsub hx)).2 rfl
    have closed : ∀ y ∈ T, c y ⊆ T := by
      intro y hy z hz
      obtain ⟨hy', hne⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨hs y hy' hz, fun eq => hne ?_⟩
      have hsub := (order y z).mp hz
      rw [eq] at hsub
      exact (eq_of_subset_of_card_le hsub (hmax y hy')).symm
    have h₁ := ih T hT closed
    have h₂ := ih (T ∩ c x)
      (Finset.ssubset_of_subset_of_ssubset inter_subset_left hT) (by
      intro y hy z hz
      obtain ⟨ht, hc⟩ := mem_inter.mp hy
      exact mem_inter.mpr ⟨closed y ht hz, (order x y).mp hc hz⟩)
    have hu : T ∪ c x = S := by
      refine Subset.antisymm (union_subset hT.1 hx') fun y hy => ?_
      by_cases hxy : c y = c x
      · exact mem_union_right _ ((order x y).mpr hxy.subset)
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, hxy⟩)
    have hi : (∑ y ∈ T ∪ c x, f y) + ∑ y ∈ T ∩ c x, f y =
        (∑ y ∈ T, f y) + ∑ y ∈ c x, f y := sum_union_inter
    rwa [hu, h₁, h₂, zero, add_zero, add_zero] at hi

/-- A degree cutoff for products of power sums. The finite index type
allows repetitions of exponents and repetitions in the list of roots. -/
theorem power_cutoff [Fintype α] [Fintype ι] (z : α → R) (e : ι → ℕ) (s : ℕ)
    (high : ∀ n, s < n → ∑ a, z a ^ n = 0)
    (large : Fintype.card α * s < ∑ i, e i) :
    ∏ i, (∑ a, z a ^ e i) = 0 := by
  classical
  rw [Fintype.prod_sum]
  let c (f : ι → α) := univ.filter fun g : ι → α => ∀ i j, f i = f j → g i = g j
  have hc (f g : ι → α) : g ∈ c f ↔ ∀ i j, f i = f j → g i = g j := by
    simp only [c, mem_filter, mem_univ, true_and]
  apply sum_closed c
  · intro f g
    constructor
    · intro h w hw
      exact (hc _ _).mpr fun i j he => (hc _ _).mp hw i j ((hc _ _).mp h i j he)
    · exact fun h => h ((hc _ _).mpr fun _ _ he => he)
  intro f
  let J := Set.range f
  let u : ι → J := Set.rangeFactorization f
  have hu : Function.Surjective u := Set.rangeFactorization_surjective
  let E (j : J) := ∑ i with u i = j, e i
  have ex : ∃ j, s < E j := by
    by_contra! hall
    have hsum : (∑ i, e i) ≤ Fintype.card α * s := by
      rw [← sum_fiberwise_of_maps_to (g := u) (t := univ) (fun _ _ => mem_univ _) e]
      calc
        _ ≤ ∑ _j : J, s := sum_le_sum fun j _ => hall j
        _ = Fintype.card J * s := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Fintype.card_le_of_injective _ Subtype.val_injective)
    exact large.not_ge hsum
  obtain ⟨j, hj⟩ := ex
  have hz : (∏ k : J, ∑ a, z a ^ E k) = 0 := prod_eq_zero (mem_univ j) (high _ hj)
  rw [Fintype.prod_sum] at hz
  refine Eq.trans ?_ hz
  symm
  refine sum_bij (fun g _ => g ∘ u) ?_ ?_ ?_ ?_
  · intro g _
    exact (hc _ _).mpr fun i k he => congrArg g (Subtype.ext he)
  · intro g _ h _ he
    exact funext fun j => by obtain ⟨i, rfl⟩ := hu j; exact congrFun he i
  · intro g hg
    choose v hv using hu
    refine ⟨g ∘ v, mem_univ _, funext fun i => (hc _ _).mp hg _ _ ?_⟩
    exact congrArg Subtype.val (hv (u i))
  · intro g _
    rw [← prod_fiberwise_of_maps_to (g := u) (t := univ) (fun _ _ => mem_univ _)
      (fun i => z ((g ∘ u) i) ^ e i)]
    apply prod_congr rfl
    intro k _
    unfold E
    rw [← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun i hi => by simp [(mem_filter.mp hi).2]

#print axioms power_cutoff

end ProximityGap.PaleyPowerLists
