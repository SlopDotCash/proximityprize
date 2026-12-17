/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Data.Finset.Prod

/-!
# Shared columns of marked sets

In §1 of `docs/research/proximity-gap/exchanged-hits.md`, a column of size
`t + 1` is occupied when it contains at least `t - 1` marks. If two occupants
share at most `t - 3` marks, equality is forced. Their two omitted marks,
each taken from three private marks, determine the column.
-/

namespace ProximityGap.ExchangePairs

open Finset

variable {α : Type*} [DecidableEq α] {A B U : Finset α} {t : ℕ}

/-- Equality holds throughout inclusion-exclusion for the two traces in `U`. -/
theorem shared_shape (ht : 3 ≤ t) (hAB : (A ∩ B).card ≤ t - 3) (hU : U.card = t + 1)
    (hA : t - 1 ≤ (A ∩ U).card) (hB : t - 1 ≤ (B ∩ U).card) :
    (A ∩ B).card = t - 3 ∧ A ∩ B ⊆ U ∧
    (A ∩ U).card = t - 1 ∧ (B ∩ U).card = t - 1 ∧ (A ∩ U) ∪ (B ∩ U) = U := by
  have hu : (A ∩ U) ∪ (B ∩ U) ⊆ U :=
    union_subset inter_subset_right inter_subset_right
  have hi : (A ∩ U) ∩ (B ∩ U) ⊆ A ∩ B := by
    intro x hx
    obtain ⟨hxA, hxB⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hxA).1, (mem_inter.mp hxB).1⟩
  have hu' := card_le_card hu
  have hi' := card_le_card hi
  have count := card_union_add_card_inter (A ∩ U) (B ∩ U)
  refine ⟨by omega, ?_, by omega, by omega, eq_of_subset_of_card_le hu (by omega)⟩
  rw [← eq_of_subset_of_card_le hi (by omega)]
  exact inter_subset_left.trans inter_subset_right

private theorem omitted (hA : A.card = t) (ht : 3 ≤ t) (hAU : (A ∩ U).card = t - 1)
    (hcommon : A ∩ B ⊆ U) : ∃ x ∈ A \ B, A \ {x} = A ∩ U := by
  have hone : (A \ U).card = 1 := by
    rw [card_sdiff, inter_comm U A]
    omega
  obtain ⟨x, hx⟩ := card_eq_one.mp hone
  have hmem : x ∈ A \ U := by rw [hx]; exact mem_singleton_self x
  obtain ⟨hxa, hxu⟩ := mem_sdiff.mp hmem
  refine ⟨x, mem_sdiff.mpr ⟨hxa, fun hxb => hxu (hcommon (mem_inter.mpr ⟨hxa, hxb⟩))⟩, ?_⟩
  rw [← hx, sdiff_sdiff_self_left]

/-- Any family of common columns embeds into the nine choices of omitted marks. -/
theorem codegree_le_nine (columns : Finset (Finset α)) (ht : 3 ≤ t)
    (hA : A.card = t) (hB : B.card = t) (hAB : (A ∩ B).card ≤ t - 3)
    (hcols : ∀ U ∈ columns, U.card = t + 1 ∧
      t - 1 ≤ (A ∩ U).card ∧ t - 1 ≤ (B ∩ U).card) : columns.card ≤ 9 := by
  by_cases h : columns.Nonempty
  · obtain ⟨V, hV⟩ := h
    obtain ⟨hv, ha, hb⟩ := hcols V hV
    have hsize := (shared_shape ht hAB hv ha hb).1
    have hleft : (A \ B).card = 3 := by rw [card_sdiff, inter_comm B A]; omega
    have hright : (B \ A).card = 3 := by rw [card_sdiff]; omega
    let pairs := (A \ B) ×ˢ (B \ A)
    let build := fun p : α × α => (A \ {p.1}) ∪ (B \ {p.2})
    have cover : columns ⊆ pairs.image build := by
      intro U hU
      obtain ⟨hu, ha', hb'⟩ := hcols U hU
      obtain ⟨_, hc, hl, hr, heq⟩ := shared_shape ht hAB hu ha' hb'
      obtain ⟨x, hx, ex⟩ := omitted hA ht hl hc
      rw [inter_comm] at hc
      obtain ⟨y, hy, ey⟩ := omitted hB ht hr hc
      refine mem_image.mpr ⟨(x, y), mem_product.mpr ⟨hx, hy⟩, ?_⟩
      exact (congrArg₂ (· ∪ ·) ex ey).trans heq
    calc
      _ ≤ (pairs.image build).card := card_le_card cover
      _ ≤ pairs.card := card_image_le
      _ = 9 := by unfold pairs; rw [card_product, hleft, hright]
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

variable {ι : Type*}

/-- Occupants of a column drawn from the given list. -/
def hits (t : ℕ) (members : Finset ι) (marks : ι → Finset α) (U : Finset α) : Finset ι :=
  members.filter fun i => t - 1 ≤ (marks i ∩ U).card

variable [DecidableEq ι]

/-- Other members whose marks differ by a triple exchange. -/
def near (t : ℕ) (members : Finset ι) (marks : ι → Finset α) (i : ι) : Finset ι :=
  members.filter fun j => j ≠ i ∧ (marks i ∩ marks j).card = t - 3

/-- All fellow occupants are neighbors, by the separation of distinct members. -/
theorem cover (t : ℕ) (members : Finset ι) (columns : Finset (Finset α))
    (marks : ι → Finset α) (ht : 3 ≤ t)
    (hsep : ∀ i ∈ members, ∀ j ∈ members, i ≠ j → (marks i ∩ marks j).card ≤ t - 3)
    (hcols : ∀ U ∈ columns, U.card = t + 1) :
    ∀ i ∈ members, ∀ U ∈ columns, i ∈ hits t members marks U →
      (hits t members marks U).erase i ⊆ near t members marks i := by
  intro i hi U hu hiu j hj
  obtain ⟨hne, hju⟩ := mem_erase.mp hj
  obtain ⟨hjm, hjcard⟩ := mem_filter.mp hju
  have h := shared_shape ht (hsep i hi j hjm hne.symm) (hcols U hu) (mem_filter.mp hiu).2 hjcard
  exact mem_filter.mpr ⟨hjm, hne, h.1⟩

/-- A neighbor pair has codegree at most nine, even for a subfamily of columns. -/
theorem pair (t : ℕ) (members : Finset ι) (columns : Finset (Finset α))
    (marks : ι → Finset α) (ht : 3 ≤ t)
    (hsize : ∀ i ∈ members, (marks i).card = t)
    (hcols : ∀ U ∈ columns, U.card = t + 1) :
    ∀ i ∈ members, ∀ j ∈ near t members marks i,
      ((columns.filter fun U => i ∈ hits t members marks U).filter
        fun U => j ∈ hits t members marks U).card ≤ 9 := by
  intro i hi j hj
  obtain ⟨hjm, _, hcommon⟩ := mem_filter.mp hj
  refine codegree_le_nine _ ht (hsize i hi) (hsize j hjm) hcommon.le ?_
  intro U hU
  obtain ⟨hu, hju⟩ := mem_filter.mp hU
  obtain ⟨hc, hiu⟩ := mem_filter.mp hu
  exact ⟨hcols U hc, (mem_filter.mp hiu).2, (mem_filter.mp hju).2⟩

#print axioms shared_shape
#print axioms codegree_le_nine
#print axioms cover
#print axioms pair

end ProximityGap.ExchangePairs
