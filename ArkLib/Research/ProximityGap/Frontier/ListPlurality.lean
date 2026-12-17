/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Weighted scalar agreement after discarding one fibre

Each site where the common multiplier is nonzero can serve at most the
most frequent scalar prediction at that label. There are fewer than h
remaining sites. This file also checks the multiplicity of choices of
a defect set when a scalar message agrees more than 33 times.
-/

set_option autoImplicit false

namespace ProximityGap.ListPlurality
open Finset

/-- Removing a label of minimum plurality leaves the full average
needed for the weighted scalar bound. -/
theorem drop_least (h L least T : ℕ) (pos : 0 < h) (small : least ≤ L)
    (hits : 34 * h * L ≤ h * (T + least) + (h - 1) * (L - least)) :
    33 * L ≤ T ∧ 33 * h * L + (L - least) ≤ h * T := by
  have strong : 33 * h * L + (L - least) ≤ h * T := by
    zify [pos, small] at hits ⊢
    linarith
  refine ⟨Nat.le_of_mul_le_mul_left ?_ pos, strong⟩
  nlinarith

/-- Choosing t of e exceptional agreements has enough multiplicity
to pay for every surplus hit. -/
theorem choice_count (e t : ℕ) (pos : 0 < t) (enough : t ≤ e) :
    e - t + 1 ≤ e.choose t := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases t with _ | t
    · omega
    by_cases eq : t = e
    · simp [eq]
    have ih' := ih (by omega)
    have add := Nat.choose_pos (show t ≤ e from by omega)
    rw [Nat.choose_succ_succ']
    omega

/-- Below the clean threshold we take all clean hits and only
enough exceptional ones to reach 33. -/
theorem changed_weight (c e : ℕ) (few : c ≤ 32) :
    c + e - 32 ≤ e.choose (33 - c) := by
  by_cases h : 33 ≤ c + e
  · have hc := choice_count e (33 - c) (by omega) (by omega)
    omega
  · omega

/-- At the clean threshold charge one prediction and each exceptional hit. -/
theorem clean_weight (e : ℕ) : 33 + e - 32 = 1 + e := by omega

/-- Only the total number of agreements is needed. -/
theorem weighted_lower {ι : Type*} (s : Finset ι) (hits : ι → ℕ)
    (total : 33 * s.card ≤ ∑ x ∈ s, hits x) :
    s.card ≤ ∑ x ∈ s, (hits x - 32) := by
  have h : ∑ x ∈ s, hits x ≤ ∑ x ∈ s, ((hits x - 32) + 32) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  omega

/-- Comparison with a reference after allowing arbitrary changes
inside the trimmed set. -/
theorem trimmed_deficit {ι : Type*} [DecidableEq ι] (s t : Finset ι)
    (M ref : ι → ℕ) (L cost : ℕ) (sub : t ⊆ s)
    (total : 33 * L ≤ ∑ i ∈ s, M i)
    (budget : (∑ i ∈ t, M i) + ∑ i ∈ s \ t, ref i ≤ 32 * L + cost) :
    L ≤ cost + ∑ i ∈ s \ t, (M i - ref i) := by
  have diff : ∑ i ∈ s \ t, M i ≤ ∑ i ∈ s \ t, (M i - ref i + ref i) :=
    sum_le_sum fun i _ => by omega
  rw [sum_add_distrib] at diff
  have split := sum_sdiff sub (f := M)
  omega

/-- If all but r nonzero sites outside the free fibres obey a reference,
the shortfall in the weighted count has to be paid for at those sites. -/
theorem physical_residual (h L cost r : ℕ) (pos : 0 < h)
    (hits : 34 * h * L ≤ h * (32 * L + cost) + (h - 1 + r) * L) :
    h * L + L ≤ h * cost + r * L := by
  zify [pos] at hits ⊢
  linarith

/-- A strict bound of 0.997 times the list size leaves at least
12584 exceptional physical positions at the production fibre size. -/
theorem residual_sites (L cost r : ℕ) (hL : 0 < L)
    (count : 4194304 * L + L ≤ 4194304 * cost + r * L)
    (upper : 1000 * cost < 997 * L) : 12584 ≤ r := by
  by_contra! h
  have small := Nat.mul_le_mul_right L (show r ≤ 12583 by omega)
  omega

#print axioms physical_residual
#print axioms residual_sites
#print axioms drop_least
#print axioms choice_count
#print axioms changed_weight
#print axioms clean_weight
#print axioms weighted_lower
#print axioms trimmed_deficit

end ProximityGap.ListPlurality
