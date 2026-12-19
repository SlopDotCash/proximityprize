/-
Copyright (c) 2026 Proximity Prize contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing one auxiliary set for a family of tangents

A negative curve gives complementary site weights between zero and its base
degree U. Rounding down their normalized mass permits a common set of sites
with no larger *aggregate* miss count. No pointwise rounding is needed.
-/

set_option autoImplicit false

namespace ProximityGap.McaFractionalMiss
open Finset

/-- Choose the k cheapest sites by induction, subtracting the minimum cost
before applying the induction hypothesis on the remaining sites. -/
theorem cheapest {α : Type*} (k : ℕ) (S : Finset α) (w cost : α → ℤ)
    (U : ℤ) (hU : 0 < U) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hcap : ∀ x ∈ S, w x ≤ U) (hc : ∀ x ∈ S, 0 ≤ cost x)
    (hmass : (k : ℤ) * U ≤ ∑ x ∈ S, w x) :
    ∃ T ⊆ S, T.card = k ∧ U * (∑ x ∈ T, cost x) ≤ ∑ x ∈ S, w x * cost x := by
  classical
  induction k generalizing S cost with
  | zero =>
    refine ⟨∅, empty_subset _, card_empty, ?_⟩
    rw [sum_empty, mul_zero]
    exact sum_nonneg (fun x hx => mul_nonneg (hw x hx) (hc x hx))
  | succ k ih =>
    have hS : S.Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hmass
      exact (not_lt_of_ge hmass) (mul_pos (by omega) hU)
    obtain ⟨x, hx, hmin⟩ := exists_min_image S cost hS
    have sub : S.erase x ⊆ S := erase_subset _ _
    have wt := sum_erase_add _ w hx
    have h' : (k : ℤ) * U ≤ ∑ i ∈ S.erase x, w i := by
      rw [Int.natCast_succ] at hmass
      linarith only [wt, hmass, hcap x hx]
    obtain ⟨T, hT, hk, bound⟩ := ih (S.erase x) (fun y => cost y - cost x)
      (fun y hy => hw y (sub hy)) (fun y hy => hcap y (sub hy))
      (fun y hy => sub_nonneg.mpr (hmin y (sub hy))) h'
    have hxT : x ∉ T := fun h => notMem_erase x S (hT h)
    refine ⟨insert x T, insert_subset hx (hT.trans sub), ?_, ?_⟩
    · rw [card_insert_of_notMem hxT, hk]
    rw [sum_insert hxT]
    have hcost := sum_erase_add S (fun i => w i * cost i) hx
    have hfloor := mul_le_mul_of_nonneg_right hmass (hc x hx)
    simp only [sum_sub_distrib, sum_const, hk, nsmul_eq_mul,
      mul_sub, ← sum_mul] at bound
    rw [Int.natCast_succ] at hfloor
    have ht := congrArg (fun z => z * cost x) wt
    linarith only [ht, hfloor, bound, hcost]

/-- Apply the selection principle to total site misses across labels.
The right hand side need not bound the misses for each individual label. -/
theorem common_sites {α β : Type*} (k : ℕ) (S : Finset α) (B : Finset β)
    (w : α → ℤ) (miss : β → α → ℤ)
    (U : ℤ) (hU : 0 < U) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hcap : ∀ x ∈ S, w x ≤ U) (hc : ∀ i ∈ B, ∀ x ∈ S, 0 ≤ miss i x)
    (hmass : (k : ℤ) * U ≤ ∑ x ∈ S, w x) :
    ∃ T ⊆ S, T.card = k ∧
      U * (∑ i ∈ B, ∑ x ∈ T, miss i x) ≤ ∑ i ∈ B, ∑ x ∈ S, w x * miss i x := by
  obtain ⟨T, ht, hk, h⟩ := cheapest k S w (fun x => ∑ i ∈ B, miss i x)
    U hU hw hcap (fun x hx => sum_nonneg (fun i hi => hc i hi x hx)) hmass
  refine ⟨T, ht, hk, ?_⟩
  rw [sum_comm, sum_comm (s := B) (t := S)]
  simp only [mul_sum] at h ⊢
  exact h

/-- Rounded missed-site cost in a real band, with the base degree cleared.
M is the *unnormalized* mass. Only the endpoint O must be integral. -/
theorem band_price (U f scale t n M O cost misses deg gap : ℤ)
    (hU : 0 < U) (hs : 0 < scale) (hf : f ≤ scale)
    (band : M ≤ U * O)
    (negative : scale * deg < f * (U * n - M))
    (restriction : U * t - M + misses ≤ deg + U * cost)
    (rounding : scale * gap ≤ scale * (t - O) - f * (n - O)) :
    U * gap + misses ≤ U * cost := by
  have h1 := mul_le_mul_of_nonneg_left band (sub_nonneg.mpr hf)
  have h2 := mul_le_mul_of_nonneg_left restriction hs.le
  have h3 := mul_le_mul_of_nonneg_left rounding hU.le
  apply le_of_mul_le_mul_left _ hs
  linarith only [h1, h2, h3, negative]

#print axioms cheapest
#print axioms common_sites
#print axioms band_price
end ProximityGap.McaFractionalMiss
