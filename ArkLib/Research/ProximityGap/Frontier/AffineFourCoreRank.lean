/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Union

/-!
# Charging repeated line incidences at a point

Summing the number of lines beyond the first in each plane covers the
number beyond the first globally. A local geometric price for this count
then implies the five-agreement bound in
`docs/research/proximity-gap/affine-four-core-defect.md`.
-/

set_option autoImplicit false

namespace ProximityGap.AffineFourCoreRank

open Finset

variable {K P X : Type*} [DecidableEq K]

/-- Use a single line as anchor. Every other line must occur together with
the anchor in some plane, at a cost of at most the local excess. -/
theorem pencil_cover (s : Finset K) (planes : Finset P) (f : P → Finset K)
    (cover : ∀ k ∈ s, ∀ j ∈ s, j ≠ k → ∃ p ∈ planes, k ∈ f p ∧ j ∈ f p) :
    s.card ≤ 1 + ∑ p ∈ planes, ((f p).card - 1) := by
  by_cases h : s.Nonempty
  · obtain ⟨k,hk⟩ := h
    let g (p : P) := if k ∈ f p then (f p).erase k else ∅
    have hsub : s.erase k ⊆ planes.biUnion g := by
      intro j hj
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      obtain ⟨p,hp,hkp,hjp⟩ := cover k hk j hj' hne
      exact mem_biUnion.mpr ⟨p,hp,by simpa [g,hkp,hne] using hjp⟩
    have hb : (s.erase k).card ≤ ∑ p ∈ planes, ((f p).card - 1) := by
      refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum ?_))
      intro p _
      by_cases hkp : k ∈ f p
      · simp [g,hkp,card_erase_of_mem hkp]
      · simp [g,hkp]
    rw [card_erase_of_mem hk] at hb
    omega
  · simp [not_nonempty_iff_eq_empty.mp h]

/-- Global charging from the local geometric estimates. The `cost` is the
number of exterior sites accounted for over all four-site lines of a heavy
plane. The exceptional indicator is one for a four-site line plus one site. -/
theorem five_hits (sites : Finset X) (planes : Finset P) (L : ℕ)
    (star : X → Finset K) (f : X → P → Finset K)
    (cost exceptional triples : P → ℕ)
    (size : sites.card = 32)
    (flags : (∑ x ∈ sites, (star x).card) = 4 * L)
    (cover : ∀ x ∈ sites, ∀ k ∈ star x, ∀ j ∈ star x, j ≠ k →
      ∃ p ∈ planes, k ∈ f x p ∧ j ∈ f x p)
    (capacity : (∑ p ∈ planes, (exceptional p + cost p)) ≤ 28 * L)
    (budget : (∑ p ∈ planes, triples p) + 4 * L ≤ 4960)
    (price : ∀ p ∈ planes, 8 + 13 * ∑ x ∈ sites, ((f x p).card - 1) ≤
      triples p + 2 * exceptional p + 2 * cost p) :
    planes.card ≤ 672 := by
  have h := sum_le_sum (s := sites) fun x hx =>
    pencil_cover (star x) planes (f x) (cover x hx)
  rw [flags, sum_add_distrib, sum_comm (s := sites) (t := planes)] at h
  have h₁ := sum_le_sum price
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, size,
    ← mul_sum] at h h₁ capacity
  omega

#print axioms pencil_cover
#print axioms five_hits

end ProximityGap.AffineFourCoreRank
