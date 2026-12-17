/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# An auxiliary coordinate for the common product of 33 labels

The large supports arise from the list of pairs consisting of an auxiliary
Laurent message and a physical message. The auxiliary coordinate distinguishes
the messages and fixes the scalar parameter. The small-support bound and
the estimate on multiplicity of a nonzero locator value are separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.ListAuxiliaryProduct
open Finset

variable {K V I X : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Recover the physical coordinate from the auxiliary one on a common line. -/
theorem recover (a b u r : K) (G D : V) (ha : a ≠ 0) (hu : u = b + a * r) :
    G + r • D = (G - (b / a) • D) + u • (a⁻¹ • D) := by
  have eq : u * a⁻¹ = b / a + r := by rw [hu]; field_simp
  rw [smul_smul, eq, add_smul]
  abel

/-- At a good site, the word value determines the scalar locator value. -/
theorem read_locator (G D : V) (nonzero : D ≠ 0) (y b l r : K) (hy : y ≠ 0)
    (eq : G + ((b - l) / y) • D = G + ((b - r) / y) • D) : l = r := by
  have cancel := add_left_cancel eq
  have zero : (((b - l) / y) - ((b - r) / y)) • D = 0 := by
    rw [sub_smul, cancel, sub_self]
  have same := sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_right nonzero)
  have hh : b - l = b - r := (div_left_inj₀ hy).mp same
  exact sub_right_inj.mp hh

/-- Two supports of size at least 153 inside 256 labels cannot have
intersection of size at most 33. -/
theorem one_support [DecidableEq I] (a b grid : Finset I) (ha : a ⊆ grid)
    (hb : b ⊆ grid) (size : grid.card ≤ 256) (large : 153 ≤ a.card)
    (big : 153 ≤ b.card) : 33 < (a ∩ b).card := by
  have := card_le_card (union_subset ha hb)
  have := card_union_add_card_inter a b
  omega

/-- At least one physical hit is outside both the selected fibres and the
zero set of the multiplier. The word giving the hits is arbitrary. -/
theorem exterior (hits selected zeros : Finset X) (h : ℕ)
    (enough : 34 * h ≤ hits.card) (sparse : selected.card ≤ 33 * h)
    (degree : zeros.card < h) : ∃ x ∈ hits, x ∉ selected ∧ x ∉ zeros := by
  classical
  by_contra! bad
  have incl : hits ⊆ selected ∪ zeros := by
    intro x hx
    by_cases sel : x ∈ selected
    · exact mem_union_left _ sel
    · exact mem_union_right _ (bad x hx sel)
  have := (card_le_card incl).trans (card_union_le selected zeros)
  omega

/-- Count one witnessing site per row. A single value is read from the
physical word at that site even when the rows have different selectors. -/
theorem site_charge {α : Type*} [DecidableEq α] (rows : Finset I) (sites : Finset X)
    (site : I → X) (loc : I → X → α) (pred : X → α) (cap : ℕ)
    (into : ∀ i ∈ rows, site i ∈ sites)
    (read : ∀ i ∈ rows, loc i (site i) = pred (site i))
    (few : ∀ x ∈ sites, (rows.filter (fun i => loc i x = pred x)).card ≤ cap) :
    rows.card ≤ sites.card * cap := by
  classical
  calc
    _ = ∑ x ∈ sites, (rows.filter (fun i => site i = x)).card :=
      card_eq_sum_card_fiberwise into
    _ ≤ ∑ _x ∈ sites, cap := by
      apply sum_le_sum
      intro x hx
      apply le_trans _ (few x hx)
      apply card_le_card
      intro i hi
      obtain ⟨mem, eq⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem, eq ▸ read i mem⟩
    _ = _ := by rw [sum_const, smul_eq_mul]

/-- Combine the imported numerical hypotheses. Neither input is proved here. -/
theorem total (rest patch : ℕ)
    (small : 1000000 * rest < 967599 * 154095187621958656428822154526901524485)
    (large : patch ≤ 2 ^ 30 * 2748060743418748785683452687) :
    1000000 * (rest + patch) < 986748 * 154095187621958656428822154526901524485 := by
  omega

#print axioms recover
#print axioms read_locator
#print axioms one_support
#print axioms exterior
#print axioms site_charge
#print axioms total
end ProximityGap.ListAuxiliaryProduct
