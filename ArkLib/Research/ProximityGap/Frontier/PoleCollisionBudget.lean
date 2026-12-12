/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum

/-! # Losing labels at exceptional primes

A pairwise collision budget over all coordinates bounds the number of
bad coordinates, even when the target is different at each coordinate
(after relabelling). For the two-pole application use a pole tag in each
target and a coordinate for each prime and each of its 128 generators.
The norm estimate and the pre-reduction family size are separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.PoleCollisionBudget
open Finset
variable {A B I : Type*} [LinearOrder A] [DecidableEq B]

private def pairs (S : Finset A) := (S ×ˢ S).filter fun h => h.1 < h.2

private def loss (S : Finset A) (f : A → B) :=
  (pairs S).filter fun h => f h.1 = f h.2

private theorem pay (S : Finset A) (f : A → B) :
    S.card ≤ (S.image f).card + (loss S f).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have mono : loss S f ⊆ loss (insert a S) f := by
      intro z hz
      obtain ⟨hz, eq⟩ := mem_filter.mp hz
      obtain ⟨hz, lt⟩ := mem_filter.mp hz
      obtain ⟨hx, hy⟩ := mem_product.mp hz
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_insert_of_mem hx, mem_insert_of_mem hy⟩, lt⟩, eq⟩
    rw [card_insert_of_notMem ha, image_insert]
    by_cases h : f a ∈ S.image f
    · rw [insert_eq_of_mem h]
      obtain ⟨b, hb, he⟩ := mem_image.mp h
      have hne : a ≠ b := fun h => ha (h.symm ▸ hb)
      have found : ∃ z, z ∈ loss (insert a S) f ∧ z ∉ loss S f := by
        rcases lt_or_gt_of_ne hne with l | l
        · exact ⟨(a,b), by simp [loss, pairs, hb, l, he], by simp [loss, pairs, ha]⟩
        · exact ⟨(b,a), by simp [loss, pairs, hb, l, he], by simp [loss, pairs, ha]⟩
      obtain ⟨z, hz, hn⟩ := found
      have hl := card_le_card (insert_subset hz mono)
      rw [card_insert_of_notMem hn] at hl
      omega
    · rw [card_insert_of_notMem h]
      have hl := card_le_card mono
      omega

/-- Costs are charged to unordered pairs. The set T may comprise all
generators of the exceptional primes, or all trial evaluation points. -/
theorem count (S : Finset A) (T : Finset I) (f : I → A → B) {b d : ℕ}
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card ≤ d)
    (bad : ∀ i ∈ T, (S.image (f i)).card ≤ b) :
    T.card * (S.card - b) ≤ S.card.choose 2 * d := by
  calc
    _ = ∑ _ ∈ T, (S.card - b) := by simp
    _ ≤ ∑ i ∈ T, (loss S (f i)).card := by
      refine sum_le_sum fun i hi => ?_
      have u := pay S (f i)
      have v := bad i hi
      omega
    _ = ∑ z ∈ pairs S, (T.filter fun i => f i z.1 = f i z.2).card := by
      simp only [loss, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ pairs S, d := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨hp, lt⟩ := mem_filter.mp hz
      exact hpair _ (mem_product.mp hp).1 _ (mem_product.mp hp).2 lt.ne
    _ = _ := by simp [pairs, card_product_filter_lt]

/-- If all evaluations are small, their number is strictly limited. -/
theorem exception_limit (S : Finset A) (T : Finset I) (f : I → A → B)
    {b d e k : ℕ} (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card ≤ d)
    (bad : ∀ i ∈ T, (S.image (f i)).card ≤ b)
    (size : T.card = 128 * e)
    (gap : S.card.choose 2 * d < 128 * k * (S.card - b)) : e < k := by
  have h := (count S T f hpair bad).trans_lt gap
  rw [size] at h
  exact lt_of_not_ge fun he =>
    h.not_ge (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he))

/-- Lower bound after fixing a common phase for both poles. -/
def labels : ℕ := 90141800925247843355251607523557376

/-- At most two prime-generator incidents per pair suffice for this
numerical bound. No hypothesis on pairs across the pole tags is needed
beyond the same budget, since different tags cannot collide. -/
theorem full_interval (S : Finset A) (T : Finset I) (f : I → A → B)
    {e : ℕ} (hs : S.card = labels)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card ≤ 2)
    (bad : ∀ i ∈ T, (S.image (f i)).card ≤ 2^128 / 3777)
    (size : T.card = 128 * e) : e < 2^120 := by
  apply exception_limit S T f hpair bad size
  rw [hs, Nat.choose_two_right]
  decide

/-- The largest group that fits 3775 times has 1111 sites. -/
theorem larger_groups (S : Finset A) (T : Finset I) (f : I → A → B)
    {e : ℕ} (hs : S.card = labels)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (T.filter fun i => f i x = f i y).card ≤ 2)
    (bad : ∀ i ∈ T, (S.image (f i)).card ≤ 2^128 / 3775)
    (size : T.card = 128 * e) : e < 2^126 := by
  apply exception_limit S T f hpair bad size
  rw [hs, Nat.choose_two_right]
  decide

/-- Verify the integer consequences of the two certified counts,
including the shift capacities and the physical error counts. -/
theorem parameters :
    (3 * 23125839625857636375866681264198123520 -
      23224916803846013329711220740532994048 + 511) / 512 = labels ∧
    (2*3777-1) * labels^2 < 2^254 ∧
    2^22 / 3777 = 1110 ∧ 124 * 2^22 + 1 - 1110 = 520092587 ∧
    2^22 / 3775 = 1111 ∧ 124 * 2^22 + 1 - 1111 = 520092586 := by
  decide

#print axioms count
#print axioms exception_limit
#print axioms full_interval
#print axioms larger_groups
#print axioms parameters

end ProximityGap.PoleCollisionBudget
