/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Occupied sites and the contact of a fixed coefficient

Use integer site counts m from M selected words. A local two-slope
coefficient bound and a global degree budget force a lower bound on
the aggregate advantage of hits over misses. The second moment puts
a discrete upper bound on the same quantity.
-/

namespace ProximityGap.OccupiedSites

open Finset

/-- Charge the same coefficient order c on hits and misses. -/
theorem site {m M h c L d : ℤ} (hm : 0 ≤ m) (hm' : m ≤ M)
    (hc : 0 ≤ c) (hd : h ≤ d + c) (hL : h ≤ L + 2*c) :
    m*h - M*c ≤ L*m + (d-L)*max (2*m-M) 0 := by
  rcases le_total (2*m-M) 0 with H | H
  · rw [max_eq_right H]
    linarith only [mul_le_mul_of_nonneg_left hL hm, mul_le_mul_of_nonneg_right H hc]
  · rw [max_eq_left H]
    have h₁ := mul_le_mul_of_nonneg_left hd H
    have h₂ := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr hm')
    linarith only [h₁, h₂]

variable {ι : Type*}

/-- The bound for a separant factor has bonus zero. For an active
equation the additional contact is retained in the conclusion. -/
theorem occupation (I : Finset ι) (m h c : ι → ℤ)
    {M A D d L B w u bonus : ℤ} (hM : 0 ≤ M)
    (hm : ∀ i ∈ I, 0 ≤ m i ∧ m i ≤ M)
    (hc : ∀ i ∈ I, 0 ≤ c i ∧ h i ≤ d + c i ∧ h i ≤ L + 2*c i)
    (hits : ∑ i ∈ I, m i = M*A)
    (degree : ∑ i ∈ I, c i ≤ B-d*D+w)
    (contact : M*(B+bonus-u) ≤ ∑ i ∈ I, m i*h i) :
    (d-L)*(M*D - ∑ i ∈ I, max (2*m i-M) 0) ≤ M*(L*(A-D)+w+u-bonus) := by
  have hs : ∑ i ∈ I, (m i*h i-M*c i) ≤
      ∑ i ∈ I, (L*m i+(d-L)*max (2*m i-M) 0) := by
    refine sum_le_sum fun i hi => ?_
    exact site (hm i hi).1 (hm i hi).2 (hc i hi).1 (hc i hi).2.1 (hc i hi).2.2
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hits] at hs
  linarith only [hs, contact, mul_le_mul_of_nonneg_left degree hM]

/-- On the parity class of M there is no integer between consecutive
allowed deviations d and d+2. -/
theorem parity_chord (m M d : ℤ) (hd : 2 ∣ M-d) :
    (2*d+2)*(2*max (2*m-M) 0 - (2*m-M)) ≤
      4*m^2-4*M*m+M^2+d*(d+2) := by
  obtain ⟨j, hj⟩ := hd
  rcases le_total (2*m-M) 0 with h | h
  · rw [max_eq_right h]
    have hn : 0 ≤ (M-2*m-d)*(M-2*m-d-2) := by
      rcases le_or_gt (M-2*m-d) 0 with h₁ | h₁
      · exact mul_nonneg_of_nonpos_of_nonpos h₁ (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith only [hn]
  · rw [max_eq_left h]
    have hn : 0 ≤ (2*m-M-d)*(2*m-M-d-2) := by
      rcases le_or_gt (2*m-M-d) 0 with h₁ | h₁
      · exact mul_nonneg_of_nonpos_of_nonpos h₁ (by omega)
      · exact mul_nonneg (by omega) (by omega)
    linarith only [hn]

/-- The pairwise moment input is the upper bound obtained by counting
the intersection of each ordered pair of different words' hit sets. -/
theorem discrete (I : Finset ι) (m : ι → ℤ)
    {M A D d : ℤ} (hd : 2 ∣ M-d) (hits : ∑ i ∈ I, m i = M*A)
    (pairs : ∑ i ∈ I, m i^2 ≤ M*A+M*(M-1)*D) :
    (2*d+2)*(2*(∑ i ∈ I, max (2*m i-M) 0) - (2*M*A-I.card*M)) ≤
      (I.card : ℤ)*(M^2+d*(d+2)) - 4*M*(M-1)*(A-D) := by
  have hs := sum_le_sum (s := I) (fun i _ => parity_chord (m i) M d hd)
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, hits, sum_const,
    nsmul_eq_mul] at hs
  linarith only [hs, pairs]

#print axioms site
#print axioms occupation
#print axioms parity_chord
#print axioms discrete

end ProximityGap.OccupiedSites
