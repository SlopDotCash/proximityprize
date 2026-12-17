/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sunflowers in a fiber of a rescaled Paley product

Large fibers contain a sunflower after forgetting slot order. A second
sunflower then supplies many independent choices of the other labels
at one fixed target. The local reconstruction argument is in the note.
-/

namespace ProximityGap.PaleyProductFibers

open Finset

variable {α : Type*} [DecidableEq α]

/-- All pairs of different members have the same intersection. -/
def Petals (s : Finset (Finset α)) (c : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ∩ b = c

/-- An upper bound for a family covered by small stars. -/
theorem star_cover (s : Finset (Finset α)) (z : Finset α) (D : ℕ)
    (hc : ∀ a ∈ s, ∃ x ∈ z, x ∈ a)
    (hd : ∀ x ∈ z, (s.filter fun a => x ∈ a).card ≤ D) :
    s.card ≤ z.card * D := by
  let f := fun x => s.filter fun a => x ∈ a
  have hsub : s ⊆ z.biUnion f := by
    intro a ha
    obtain ⟨x, hx, hxa⟩ := hc a ha
    exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨ha, hxa⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa using sum_le_sum hd

/-- A largest disjoint family covers all nonempty members through its union. -/
theorem cover (s : Finset (Finset α)) (hn : ∀ a ∈ s, a.Nonempty) :
    ∃ t ⊆ s, Petals t ∅ ∧ ∀ a ∈ s, ∃ x ∈ t.biUnion id, x ∈ a := by
  classical
  let choices := s.powerset.filter fun t => Petals t ∅
  have h0 : (∅ : Finset (Finset α)) ∈ choices := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp [Petals]⟩
  obtain ⟨t, ht, hmax⟩ := choices.exists_max_image card ⟨_, h0⟩
  obtain ⟨hts, hp⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hts
  refine ⟨t, hsub, hp, ?_⟩
  intro a ha
  by_contra! h
  have hnot : a ∉ t := by
    intro hat
    obtain ⟨x, hx⟩ := hn a ha
    exact h x (mem_biUnion.mpr ⟨a, hat, hx⟩) hx
  have he (b : Finset α) (hb : b ∈ t) : a ∩ b = ∅ := by
    ext x
    simp only [mem_inter, notMem_empty, iff_false]
    exact fun hx => h x (mem_biUnion.mpr ⟨b, hb, hx.2⟩) hx.1
  have hi : insert a t ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hsub), ?_⟩
    intro b hb c hc hne
    rcases mem_insert.mp hb with hba | hbt
    · subst b
      rcases mem_insert.mp hc with hca | hct
      · exact (hne hca.symm).elim
      · exact he _ hct
    · rcases mem_insert.mp hc with hca | hct
      · subst c
        rw [inter_comm]
        exact he _ hbt
      · exact hp _ hbt _ hct hne
  have := hmax _ hi
  rw [card_insert_of_notMem hnot] at this
  omega

/-- A uniform family of size greater than d! k^d has k+1 petals. -/
theorem sunflower (d k : ℕ) (s : Finset (Finset α))
    (hd : ∀ a ∈ s, a.card = d) (hs : d.factorial * k ^ d < s.card) :
    ∃ t ⊆ s, k < t.card ∧ ∃ c, Petals t c := by
  induction d generalizing s with
  | zero =>
    have hsub : s ⊆ {∅} := by
      intro a ha
      exact mem_singleton.mpr (card_eq_zero.mp (hd a ha))
    have := card_le_card hsub
    simp only [card_singleton] at this
    simp at hs
    omega
  | succ d ih =>
    obtain ⟨t, ht, hp, hc⟩ := cover s fun a ha => card_pos.mp (by rw [hd _ ha]; omega)
    by_cases hlarge : k < t.card
    · exact ⟨t, ht, hlarge, ∅, hp⟩
    have hz : (t.biUnion id).card ≤ k * (d + 1) := by
      refine card_biUnion_le.trans ?_
      calc
        _ = ∑ _ ∈ t, (d + 1) := sum_congr rfl fun a ha => hd a (ht ha)
        _ ≤ k * (d + 1) := by simpa using Nat.mul_le_mul_right (d + 1) (le_of_not_gt hlarge)
    obtain ⟨x, hx⟩ : ∃ x : α, d.factorial * k ^ d < (s.filter fun a => x ∈ a).card := by
      by_contra! h
      have hbound := star_cover s (t.biUnion id) _ hc (fun y _ => h y)
      apply (not_le_of_gt hs)
      refine hbound.trans ((Nat.mul_le_mul_right _ hz).trans ?_)
      rw [Nat.factorial_succ, pow_succ]
      exact le_of_eq (by ring)
    let u := s.filter fun a => x ∈ a
    let v := u.image fun a => a.erase x
    have hv : v.card = u.card := by
      apply card_image_of_injOn
      exact fun _ ha _ hb he => erase_injOn' x (mem_filter.mp ha).2 (mem_filter.mp hb).2 he
    have hvd : ∀ a ∈ v, a.card = d := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨hbs, hbx⟩ := mem_filter.mp hb
      rw [card_erase_of_mem hbx, hd _ hbs]
      omega
    obtain ⟨w, hw, hwk, c, hpet⟩ := ih v hvd (by rw [hv]; exact hx)
    have hnx (a : Finset α) (ha : a ∈ w) : x ∉ a := by
      obtain ⟨b, _, rfl⟩ := mem_image.mp (hw ha)
      simp
    refine ⟨w.image (insert x), ?_, ?_, insert x c, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      obtain ⟨e, he, rfl⟩ := mem_image.mp (hw hb)
      rw [insert_erase (mem_filter.mp he).2]
      exact (mem_filter.mp he).1
    · rw [card_image_of_injOn]
      · exact hwk
      · intro a ha b hb he
        have he' := congrArg (fun e : Finset α => e.erase x) he
        simpa [hnx a ha, hnx b hb] using he'
    · intro a ha b hb hne
      obtain ⟨u', hu', rfl⟩ := mem_image.mp ha
      obtain ⟨v', hv', rfl⟩ := mem_image.mp hb
      have hne' : u' ≠ v' := fun h => hne (congrArg (insert x) h)
      rw [← hpet _ hu' _ hv' hne']
      ext y
      by_cases h : y = x <;> simp [h]

/-- A slot belonging to a petal does not occur on any other petal. -/
theorem fresh {s : Finset (Finset α)} {c a b : Finset α} {x : α}
    (hp : Petals s c) (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b)
    (hx : x ∈ a \ c) : x ∉ b := by
  obtain ⟨hxa, hxc⟩ := mem_sdiff.mp hx
  intro hxb
  exact hxc (hp a ha b hb hne ▸ mem_inter.mpr ⟨hxa, hxb⟩)

/-- One incident edge at a target determines its scalar. Two different
partners then determine the target itself. -/
theorem recover {F : Type*} [Field F] (x x' a a' y z : F) (ha : a ≠ 0)
    (hyz : y ≠ z) (hy : a * (x - y) = a' * (x' - y))
    (hz : a * (x - z) = a' * (x' - z)) : x = x' := by
  have he : a = a' := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hyz)
    calc
      a * (y - z) = a * (x - z) - a * (x - y) := by ring
      _ = a' * (y - z) := by rw [hz, hy]; ring
  rw [← he] at hy
  exact sub_left_inj.mp (mul_left_cancel₀ ha hy)

/-- If large fibers lose at most half to a remainder then the retained
tuples account for at least half their mass. -/
theorem remainder {ι : Type*} (s : Finset ι) (ret lost : ι → ℕ)
    (h : ∀ i ∈ s, 2 * lost i ≤ ret i + lost i) :
    ∑ i ∈ s, (ret i + lost i) ≤ 2 * ∑ i ∈ s, ret i := by
  rw [mul_sum]
  exact sum_le_sum fun i hi => by have := h i hi; omega

/-- Numerical bound for the exponent in the two rounds of sampling. -/
theorem exponents (d : ℕ) (hd : 2 ≤ d) :
    d < 2 * d ∧ 2 * d + 1 < 4 * d * d := by
  constructor
  · omega
  · nlinarith

/-- Entropy gain for one multiplication from repeated products.
The hypothesis on increments follows from data processing. -/
theorem growth (H : ℕ → ℝ) (L : ℕ) (a b : ℝ)
    (hl : L * a - b ≤ H L)
    (h : ∀ i ∈ range L, H (i + 1) - H i ≤ H 1 - H 0) :
    L * a - b - H 0 ≤ L * (H 1 - H 0) := by
  have hu := sum_le_sum h
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at hu
  linarith

#print axioms fresh
#print axioms recover
#print axioms remainder
#print axioms exponents
#print axioms growth
/-- When two unknowns occur on opposite sides of the comparison, it is
enough to specialize the interpolation identity to equal anchor variables. -/
theorem paired {F : Type*} [Field F] (x w x' w' c c' : F) (r s : ℕ)
    (hr : 0 < r) (hs : 0 < s) (h : x ≠ w) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (he : ∀ t, c * (x - t) ^ r * (w' - t) ^ s =
      c' * (x' - t) ^ r * (w - t) ^ s) :
    x' = x ∧ w' = w := by
  constructor
  · by_contra hn
    have hzero := he x
    rw [sub_self, zero_pow hr.ne', mul_zero, zero_mul] at hzero
    exact (mul_ne_zero (mul_ne_zero hc' (pow_ne_zero _ (sub_ne_zero.mpr hn)))
      (pow_ne_zero _ (sub_ne_zero.mpr h.symm))) hzero.symm
  · by_contra hn
    have hzero := he w
    rw [sub_self, zero_pow hs.ne', mul_zero] at hzero
    exact (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (sub_ne_zero.mpr h)))
      (pow_ne_zero _ (sub_ne_zero.mpr hn))) hzero

/-- A disjoint packing short of k forces a cover of size at most d*k. -/
theorem small_cover (s : Finset (Finset α)) (d k : ℕ)
    (hn : ∀ a ∈ s, a.Nonempty) (hd : ∀ a ∈ s, a.card ≤ d)
    (h : ∀ t ⊆ s, Petals t ∅ → t.card ≤ k) :
    ∃ z : Finset α, z.card ≤ k * d ∧ ∀ a ∈ s, ∃ x ∈ z, x ∈ a := by
  obtain ⟨t, ht, hp, hc⟩ := cover s hn
  refine ⟨t.biUnion id, card_biUnion_le.trans ?_, hc⟩
  calc
    _ ≤ ∑ _ ∈ t, d := sum_le_sum fun a ha => hd a (ht ha)
    _ ≤ k * d := by simpa using Nat.mul_le_mul_right d (h t ht hp)

/-- For residual size at least two, even the last square-root many labels
cost at most the desired order in the peeling bound. -/
theorem residue (m n d : ℕ) (h : n * n ≤ m) : n ^ (d + 2) ≤ m ^ (d + 1) := by
  have hn : n ≤ m := (Nat.le_mul_self n).trans h
  rw [pow_add, pow_two, pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hn _) h

/-- Summing the cost of one peeling step and restoring the pinned labels. -/
theorem restore (m n b C : ℕ) :
    m ^ b * (m * (C * m ^ n)) = C * m ^ (b + n + 1) := by
  rw [pow_succ, pow_add]
  ring

#print axioms paired
#print axioms small_cover
#print axioms residue
#print axioms restore

#print axioms star_cover
#print axioms cover
#print axioms sunflower

end ProximityGap.PaleyProductFibers
