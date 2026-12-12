/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Ring

/-!
# Fixed-size concentration of hit frequencies

Cauchy–Schwarz on the selected sites and their complement retains the exact
factor h(n − h). The scaled second moment allows integer population counts
as well as normalized frequencies. No division by a subset size is needed.
-/

namespace ProximityGap.FixedHitFrequency

open Finset

variable {ι R : Type*} {sites H : Finset ι}

section Counts

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {A M : R}

/-- A fixed subset's deviation from its share of the total mass. M bounds
the second moment multiplied by the total number of sites. -/
theorem centered (hH : H ⊆ sites) (p : ι → R) (ha : ∑ i ∈ sites, p i = A)
    (hm : (sites.card : R) * (∑ i ∈ sites, p i ^ 2) ≤ M) :
    ((sites.card : R) * (∑ i ∈ H, p i) - (H.card : R) * A) ^ 2 ≤
      (H.card : R) * ((sites.card : R) - H.card) * (M - A ^ 2) := by
  classical
  let n : R := sites.card
  let h : R := H.card
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hh : 0 ≤ h := Nat.cast_nonneg _
  have hnh : 0 ≤ n - h := sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card hH))
  have hs : ∑ i ∈ sites \ H, p i = A - ∑ i ∈ H, p i :=
    eq_sub_of_add_eq ((sum_sdiff hH).trans ha)
  have hcard : ((sites \ H).card : R) = n - h := by
    simp only [card_sdiff_of_subset hH, Nat.cast_sub (card_le_card hH), n, h]
  have hc := sq_sum_le_card_mul_sum_sq (f := p) (s := sites \ H)
  rw [hs, hcard] at hc
  have hb := sq_sum_le_card_mul_sum_sq (f := p) (s := H)
  calc
    _ = n * ((n - h) * (∑ i ∈ H, p i) ^ 2 + h * (A - ∑ i ∈ H, p i) ^ 2) -
          h * (n - h) * A ^ 2 := by unfold n h; ring
    _ ≤ n * ((n - h) * (h * ∑ i ∈ H, p i ^ 2) +
          h * ((n - h) * ∑ i ∈ sites \ H, p i ^ 2)) - h * (n - h) * A ^ 2 :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left hb hnh) (mul_le_mul_of_nonneg_left hc hh)) hn) _
    _ = h * (n - h) * (n * (∑ i ∈ sites, p i ^ 2) - A ^ 2) := by
      rw [← sum_sdiff hH (f := fun i => p i ^ 2)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right hm _) (mul_nonneg hh hnh)

/-- A hit counts positively and a miss negatively. For integer columns L is
the list size, and for normalized frequencies L is one. -/
theorem hit_miss (hH : H ⊆ sites) (p : ι → R) (L : R) (ha : ∑ i ∈ sites, p i = A)
    (hm : (sites.card : R) * (∑ i ∈ sites, p i ^ 2) ≤ M) :
    ((sites.card : R) * (∑ i ∈ H, (2 * p i - L)) - (H.card : R) * (2 * A - sites.card * L)) ^ 2 ≤
      4 * ((H.card : R) * ((sites.card : R) - H.card) * (M - A ^ 2)) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (centered hH p ha hm)
    (show (0 : R) ≤ 4 by positivity))
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  ring

end Counts

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {A D : R}

private theorem scale_moment (p : ι → R)
    (hm : ∑ i ∈ sites, p i ^ 2 ≤ D + 1 / (sites.card : R)) :
    (sites.card : R) * (∑ i ∈ sites, p i ^ 2) ≤ sites.card * D + 1 := by
  by_cases hn : (sites.card : R) = 0
  · simp [hn]
  refine (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg sites.card)).trans ?_
  rw [mul_add, mul_one_div_cancel hn]

/-- Fixed-set deviation with a normalized diagonal allowance of 1/n. -/
theorem frequency_centered (hH : H ⊆ sites) (p : ι → R) (ha : ∑ i ∈ sites, p i = A)
    (hm : ∑ i ∈ sites, p i ^ 2 ≤ D + 1 / (sites.card : R)) :
    ((sites.card : R) * (∑ i ∈ H, p i) - (H.card : R) * A) ^ 2 ≤
      (H.card : R) * ((sites.card : R) - H.card) * (sites.card * D + 1 - A ^ 2) :=
  centered hH p ha (scale_moment p hm)

/-- Hit-minus-miss deviation for the same normalized frequencies. -/
theorem frequency (hH : H ⊆ sites) (p : ι → R) (ha : ∑ i ∈ sites, p i = A)
    (hm : ∑ i ∈ sites, p i ^ 2 ≤ D + 1 / (sites.card : R)) :
    ((sites.card : R) * (∑ i ∈ H, (2 * p i - 1)) - (H.card : R) * (2 * A - sites.card)) ^ 2 ≤
      4 * ((H.card : R) * ((sites.card : R) - H.card) * (sites.card * D + 1 - A ^ 2)) := by
  simpa only [mul_one] using hit_miss hH p 1 ha (scale_moment p hm)

#print axioms frequency_centered
#print axioms centered
#print axioms hit_miss
#print axioms frequency

end ProximityGap.FixedHitFrequency
