/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ExchangeBudget
import ArkLib.Research.ProximityGap.Frontier.ExchangePairs
import ArkLib.Research.ProximityGap.Frontier.ExchangeSubsets

/-!
# The two-error bounds from a bound on neighbors

A list is represented by a finite family of marked subsets of a ground set.
It suffices to bound the number of other members intersecting a member in
exactly h - 1 sites. That estimate is the algebraic part of the argument.
All incidence counts, the parity weighting and the final integer ceilings
are derived here from this one extra bound.
-/

namespace ProximityGap.ExchangeMarkings

open Finset ExchangePairs ExchangeBudget

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

theorem bound {G P : Finset α} {members : Finset ι} {marks : ι → Finset α}
    {h limit : ℕ} (test : check h limit = true) (hh : 3 ≤ h)
    (cg : G.card = 2 * h) (hp : P ⊆ G) (cp : P.card = h)
    (sub : ∀ i ∈ members, marks i ⊆ G)
    (size : ∀ i ∈ members, (marks i).card = h + 2)
    (sep : ∀ i ∈ members, ∀ l ∈ members, i ≠ l → (marks i ∩ marks l).card ≤ h - 1)
    (deg : ∀ i ∈ members, (near (h + 2) members marks i).card ≤
      degree h (P \ marks i).card) : members.card ≤ limit := by
  let cols := G.powersetCard (h + 3)
  have hc : ∀ U ∈ cols, U.card = h + 2 + 1 :=
    fun _ hU => (mem_powersetCard.mp hU).2
  have ht : 3 ≤ h + 2 := by omega
  have sep' : ∀ i ∈ members, ∀ l ∈ members, i ≠ l →
      (marks i ∩ marks l).card ≤ h + 2 - 3 := by
    rw [show h + 2 - 3 = h - 1 by omega]
    exact sep
  apply ExchangeBudget.bound (columns := cols) (hits := hits (h + 2) members marks)
    (near := near (h + 2) members marks) (r := fun i => (P \ marks i).card)
    (j := fun U => (P \ U).card) test
  refine ⟨fun _ _ => filter_subset _ _, ?_, ?_, ?_, ?_, ?_, deg,
    cover _ _ _ _ ht sep' hc, pair _ _ _ _ ht size hc⟩
  · intro i hi
    have le : (P \ marks i).card ≤ (G \ marks i).card :=
      card_le_card fun _ hx => mem_sdiff.mpr ⟨hp (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    rw [card_sdiff_of_subset (sub i hi), cg, size i hi] at le
    omega
  · intro U hU
    have le : (P \ U).card ≤ (G \ U).card :=
      card_le_card fun _ hx => mem_sdiff.mpr ⟨hp (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
    rw [card_sdiff_of_subset (mem_powersetCard.mp hU).1, cg, hc U hU] at le
    omega
  · intro U hU i hi
    obtain ⟨him, hit⟩ := mem_filter.mp hi
    exact ExchangeSubsets.shift P (size i him) (hc U hU) hit
  · exact fun _ hj => ExchangeSubsets.histogram hp cg cp (mem_range.mp hj)
  · intro i hi
    have eq : (cols.filter fun U => i ∈ hits (h + 2) members marks U) =
        (cols.filter fun U => h + 2 - 1 ≤ (marks i ∩ U).card) := by
      ext U
      simp only [hits, mem_filter, hi, true_and]
    rw [eq, show cols = G.powersetCard (h + 2 + 1) from rfl,
      ExchangeSubsets.occupancy (sub i hi) (by omega) (size i hi), cg,
      show 2 * h - (h + 2) = h - 2 by omega]
    rfl

#print axioms bound

end ProximityGap.ExchangeMarkings
