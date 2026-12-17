/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import ArkLib.Research.ProximityGap.Frontier.ListPoleComponents

/-!
# Charging exceptional and independent completions separately

One family uses small irreducible components. In the other family the
six intersections at pairs of marked labels leave at most nine valid
points on each hyperplane. We use the fourth-order count in the note.
-/

set_option autoImplicit false
namespace ProximityGap.ListFourDefects
open Finset

/-- The nine-point bound after deleting fixed intersections. -/
theorem at_most_nine (m : ℕ) (bound : 6 + m ≤ 5 * 3) : m ≤ 9 := by
  omega

/-- Secant through the costs at 62 and 63 completions. -/
theorem four_cost (d e : ℕ) (ordered : d * (d - 1) * (d - 9) ^ 2 ≤ e) :
    766258 * d ≤ 36884358 + e := by
  by_cases lo : d ≤ 9
  · omega
  have one : (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) := by omega
  have nine : (d : ℤ) - 9 = ((d - 9 : ℕ) : ℤ) := by omega
  have count : (d : ℤ) * (d - 1) * (d - 9) ^ 2 ≤ e := by
    rw [one, nine]
    exact_mod_cast ordered
  have sign : 0 ≤ ((d : ℤ) - 62) * (d - 63) := by
    rcases le_or_gt d 62 with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have step := mul_nonneg sign (show 0 ≤ (d : ℤ) ^ 2 + 106 * d + 9443 by positivity)
  have final : 766258 * (d : ℤ) ≤ 36884358 + e := by
    linarith
  omega

/-- Each selector deletes one of 406 pairs. Irreducible cores are charged
using independent tuples. Every exceptional core has at most 114 completions. -/
theorem four_charge {ι : Type*} (regular : Finset ι) (d e : ι → ℕ) (m bad : ℕ)
    (cover : 406 * m ≤ (∑ i ∈ regular, d i) + 114 * bad)
    (bound : ∀ i ∈ regular, d i * (d i - 1) * (d i - 9) ^ 2 ≤ e i) :
    766258 * 406 * m ≤
      36884358 * regular.card + (∑ i ∈ regular, e i) + 766258 * 114 * bad := by
  have h := sum_le_sum fun i hi => four_cost (d i) (e i) (bound i hi)
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
  omega

/-- A fixed pair product gives a matching of disjoint pairs. -/
theorem pairing {K : Type*} [Field K] (a x y : K) (ne : a ≠ 0)
    (same : a * x = a * y) : x = y :=
  mul_left_cancel₀ ne same

/-- Each 27-set gives at least 338 deletions avoiding the one exceptional
product. Distinct sets have distinct images for every such deletion. -/
theorem many_deletions {ι α : Type*} (sets : Finset ι) (cores : Finset α)
    (used : ι → Finset α)
    (inside : ∀ i ∈ sets, used i ⊆ cores)
    (loss : ∀ i ∈ sets, 351 ≤ (used i).card + 13)
    (disjoint : Set.PairwiseDisjoint (↑sets) used) :
    338 * sets.card ≤ cores.card := by
  classical
  have incl : sets.biUnion used ⊆ cores := by
    intro z hz
    obtain ⟨i, hi, mem⟩ := mem_biUnion.mp hz
    exact inside _ hi mem
  have total := card_le_card incl
  rw [card_biUnion disjoint] at total
  have lower := sum_le_sum (s := sets) fun i hi =>
    (show 338 ≤ (used i).card from by have := loss i hi; omega)
  rw [sum_const, smul_eq_mul] at lower
  omega

#print axioms at_most_nine
#print axioms four_cost
#print axioms four_charge
#print axioms pairing
#print axioms many_deletions
end ProximityGap.ListFourDefects
