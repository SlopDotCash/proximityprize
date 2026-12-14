/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Packing corrected square classes

Application of product height bounds to a common field of polynomial degree.
The height and exceptional-set inputs are external.
-/

namespace ProximityGap.PaleyPackedFields

open Finset

variable {ι G : Type*}

/-- Dissociation up to twice the sample length gives a bound on the number
of disjoint blocks in terms of the kernel size. -/
theorem packing [CommGroup G] [Fintype G] (s : Finset ι) (f : ι → G)
    (h₂ : ∀ x : G, x * x = 1) (l : ℕ)
    (hd : ∀ u ⊆ s, u.card ≤ 2 * l → Even u.card → (∏ i ∈ u, f i) = 1 → u = ∅) :
    s.card.choose l ≤ Fintype.card G := by
  classical
  rw [← card_powersetCard, ← card_univ]
  apply card_le_card_of_injOn (fun u => ∏ i ∈ u, f i) (fun _ _ => mem_univ _)
  intro a ha b hb h
  obtain ⟨has, hal⟩ := mem_powersetCard.mp ha
  obtain ⟨hbs, hbl⟩ := mem_powersetCard.mp hb
  change (∏ i ∈ a, f i) = ∏ i ∈ b, f i at h
  rw [← prod_inter_mul_prod_sdiff a b f, ← prod_inter_mul_prod_sdiff b a f, inter_comm b a] at h
  have he := mul_left_cancel h
  have hsub : (a \ b) ∪ (b \ a) ⊆ s :=
    union_subset (sdiff_subset.trans has) (sdiff_subset.trans hbs)
  have hc : ((a \ b) ∪ (b \ a)).card ≤ 2 * l := by
    have hu := card_union_le (a \ b) (b \ a)
    have ha' : (a \ b).card ≤ a.card := card_le_card sdiff_subset
    have hb' : (b \ a).card ≤ b.card := card_le_card sdiff_subset
    omega
  have hp : (∏ i ∈ (a \ b) ∪ (b \ a), f i) = 1 := by
    have hdis : Disjoint (a \ b) (b \ a) :=
      disjoint_left.mpr fun ⦃_⦄ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    rw [prod_union hdis, he, h₂]
  have hev : Even ((a \ b) ∪ (b \ a)).card := by
    have hdis : Disjoint (a \ b) (b \ a) :=
      disjoint_left.mpr fun ⦃_⦄ hi hj => (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1
    rw [card_union_of_disjoint hdis]
    have h₁ := card_sdiff_add_card_inter a b
    have h₂' := card_sdiff_add_card_inter b a
    rw [inter_comm b a] at h₂'
    exact ⟨(a \ b).card, by omega⟩
  have eq := hd _ hsub hc hev hp
  ext i
  have hi : i ∉ (a \ b) ∪ (b \ a) := by simp [eq]
  simp only [mem_union, mem_sdiff] at hi
  exact ⟨fun hia => Classical.byContradiction fun hib => hi (.inl ⟨hia, hib⟩),
    fun hib => Classical.byContradiction fun hia => hi (.inr ⟨hib, hia⟩)⟩

/-- A large star has many pairs of edges with the same opposite label pair. -/
theorem star (s : Finset ι) (d : ι → ℝ) (E : ℝ)
    (h : ∑ i ∈ s, d i * (d i - 1) ≤ 2 * E) :
    (∑ i ∈ s, d i) ^ 2 ≤ s.card * (2 * E + ∑ i ∈ s, d i) := by
  have hc : (∑ i ∈ s, d i) ^ 2 ≤ s.card * ∑ i ∈ s, d i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) d
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [← sub_le_iff_le_add, ← sum_sub_distrib]
  simpa only [mul_sub, mul_one, sq] using h

/-- The two counting regimes after Cauchy over the smaller support. -/
theorem dichotomy (E A B : ℝ) (he : 0 ≤ E) (h : E ^ 2 ≤ A * E + B) :
    E ≤ 2 * A ∨ E ^ 2 ≤ 2 * B := by
  by_cases ha : E ≤ 2 * A
  · exact .inl ha
  · have hh := mul_le_mul_of_nonneg_right (le_of_not_ge ha) he
    right
    nlinarith

/-- Two remaining support sizes u ≤ v, with h labels fixed in the hitting set.
The desired exponent is t + (u+v+h)/2. The hitting set costs at most h/4. -/
theorem exponent (t u v h : ℝ) (ht : 2 ≤ t) (huv : u ≤ v) (hh : 0 ≤ h)
    (hv : v ≤ 2 * t) :
    h / 4 + max (u + 2) (v + u / 2) ≤ t + (u + v + h) / 2 := by
  rw [← le_sub_iff_add_le', max_le_iff]
  constructor <;> linarith

/-- A code in which each active coordinate occurs in half the words and
every word has at most four ones can vary in at most eight positions. -/
theorem active (words ones positions : ℕ) (hw : 0 < words)
    (hf : words * positions = 2 * ones) (hs : ones ≤ words * 4) : positions ≤ 8 := by
  apply le_of_mul_le_mul_left _ hw
  omega

/-- The strong star estimate leaves enough slack in the pruning constant. -/
theorem charge (m retained deleted : ℝ) (hr : retained ≤ 43 / 4 * m ^ 3)
    (hd : deleted ≤ m ^ 3 / 4) :
    retained + deleted ≤ 11 * m ^ 3 := by
  linarith

/-- The compatible triples or the incompatible pairs control a path family. -/
theorem paths (f g b : ℝ) (hf : 0 ≤ f) (h : f ^ 3 ≤ g + 3 * f * b) :
    f ^ 3 ≤ 2 * g ∨ f ^ 2 ≤ 6 * b := by
  by_cases h₁ : f ^ 2 ≤ 6 * b
  · exact .inr h₁
  · left
    nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge h₁) hf]

/-- Both upper bounds for a dyadic piece balance at the same exponent. -/
theorem balance (r x u : ℝ) (hx : 10 * x = 1 + r) (hu : 2 * u = 5 - r) :
    (u + 8) / 3 - 2 * (1 - x) / 3 = 3 - x ∧
    (u + 10) / 4 - (1 - x) / 4 = 3 - x ∧
    1 / 9 - x = (1 / 9 - r) / 10 := by
  constructor
  · linarith
  constructor <;> linarith

/-- The core coefficient after paying for the ample height. -/
theorem boundary (a : ℝ) (ha : a ≤ 45 / 11) :
    0 ≤ 1 / 50 - a / 256 := by linarith

#print axioms paths
#print axioms balance
#print axioms boundary
#print axioms packing
#print axioms star
#print axioms dichotomy
#print axioms exponent
#print axioms active
#print axioms charge

end ProximityGap.PaleyPackedFields
