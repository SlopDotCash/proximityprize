/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import Mathlib.Tactic

/-!
# Saving the sampled 32nd agreement

A sample independently picks a physical site in each fibre. Its number
of agreements can be much lower than its mean. The cost in the
31-subset packing controls the probability of that event.

The polynomial-module descent, upper bounds for the two shadow counts,
and the geometric classification of exchanges are separate inputs.
-/

set_option autoImplicit false
namespace ProximityGap.ListPhysicalDescent
open Finset

/-- A supporting line above the threshold and a fixed additional
charge below it. State the inequality in the natural numbers. -/
theorem sampling_line (j : ℕ) :
    496 * j + (if j < 32 then 465 else 0) ≤ j.choose 31 + 15840 := by
  by_cases h : j < 32
  · rw [ite_eq_left h]
    by_cases e : j = 31
    · subst j
      decide
    omega
  rw [ite_eq_right h, add_zero]
  have hj : 32 ≤ j := by omega
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    have step : 496 ≤ j.choose 30 :=
      le_trans (by decide : 496 ≤ (32 : ℕ).choose 30) (Nat.choose_le_choose 30 hj)
    rw [Nat.choose_succ_succ, show Nat.succ 30 = 31 from rfl]
    omega

/-- The 31-subset budget pays for discarded samples. One can use all
message and sample pairs as the index type. -/
theorem small_sample_tail {ι : Type*} (S : Finset ι) (hits : ι → ℕ)
    (mean : 32 * S.card ≤ ∑ a ∈ S, hits a)
    (packing : 1000 * (∑ a ∈ S, (hits a).choose 31) ≤ 42283 * S.card) :
    1000 * (S.filter fun a => hits a < 32).card ≤ 23 * S.card := by
  have h := sum_le_sum (s := S) fun a _ => sampling_line (hits a)
  have mark : (∑ a ∈ S, if hits a < 32 then 465 else 0) =
      (S.filter fun a => hits a < 32).card * 465 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
  simp only [sum_add_distrib, mark, ← mul_sum, sum_const, smul_eq_mul] at h
  omega

/-- For one product bucket, either a removed site belongs to one of its
pairs or it leaves the number of pairs unchanged. This is the finite
identity used to lift losses on a selector to its shadows. -/
theorem deletion_price {ι : Type*} [DecidableEq ι] (S A : Finset ι) (t : ℕ) (g : ℕ → ℝ)
    (h : A ⊆ S) (hc : S.card = 32) (ha : A.card = 2 * t) :
    (∑ x ∈ S, if x ∈ A then g (t-1) else g t) =
      (32 - 2 * (t : ℝ)) * g t + 2 * (t : ℝ) * g (t-1) := by
  classical
  rw [← sum_sdiff h]
  have hout : (∑ x ∈ S \ A, if x ∈ A then g (t-1) else g t) = (S \ A).card * g t := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => ite_eq_right (mem_sdiff.mp hx).2
  have hin : (∑ x ∈ A, if x ∈ A then g (t-1) else g t) = A.card * g (t-1) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => ite_eq_left hx
  rw [hout, hin, card_sdiff_of_subset h, Nat.cast_sub (card_le_card h), hc, ha]
  push_cast
  ring

/-- The lower cost from 30-cores and the upper cost from gain pairs
are incompatible, even with conservative rounded constants. -/
theorem incompatible (v : ℝ) (kept : 0.977 ≤ v)
    (bounds : (496 * v - 11) ^ 2 ≤
      5.845 * ((496 + 24976) * v + 3922 + 3 * (2464 * v + 267))) : False := by
  nlinarith [sq_nonneg (v - 0.977)]

#print axioms sampling_line
#print axioms small_sample_tail
#print axioms deletion_price
#print axioms incompatible
end ProximityGap.ListPhysicalDescent
