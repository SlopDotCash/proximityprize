/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite estimates for the routed Paley witness

The entropy comparison is on the support of the first law. The
decoupled law may assign some of its mass outside that support.
-/

namespace ProximityGap.PaleyWalkWitness

open Finset Real

variable {ι : Type*}

/-- Some interval in a bounded entropy budget has small increase. -/
theorem slow_scale (H : ℕ → ℝ) (N : ℕ) (δ : ℝ)
    (h : H N - H 0 < N * δ) :
    ∃ i ∈ range N, H (i + 1) - H i < δ := by
  by_contra! hh
  have ht := sum_le_sum hh
  rw [sum_range_sub, sum_const, card_range, nsmul_eq_mul] at ht
  exact (not_le_of_gt h) ht

/-- A finite entropy inequality, with an arbitrary positive change of weights. -/
theorem entropy_test (s : Finset ι) (p q w : ι → ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i) (hw : ∀ i ∈ s, 0 < w i)
    (hs : ∑ i ∈ s, p i = 1) (ht : ∑ i ∈ s, q i * w i ≤ 2) :
    ∑ i ∈ s, p i * log (w i) ≤ (∑ i ∈ s, p i * log (p i / q i)) + 1 := by
  have hi (i : ι) (h : i ∈ s) :
      p i * log (w i) - p i * log (p i / q i) ≤ q i * w i - p i := by
    have a := hp i h
    have b := hq i h
    have c := hw i h
    rw [← mul_sub, ← log_div c.ne' (div_pos a b).ne']
    refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) a.le).trans ?_
    apply le_of_eq
    field_simp
  have ht' := sum_le_sum hi
  rw [sum_sub_distrib, sum_sub_distrib, hs] at ht'
  linarith

/-- An event rare for the independent law is rare for a law of small relative entropy. -/
theorem event_cost (s : Finset ι) (p q : ι → ℝ) (bad : ι → Prop) [DecidablePred bad]
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hs : ∑ i ∈ s, p i = 1) (ht : ∑ i ∈ s, q i ≤ 1)
    (L : ℝ) (hb : (∑ i ∈ s with bad i, q i) * exp L ≤ 1) :
    (∑ i ∈ s with bad i, p i) * L ≤ (∑ i ∈ s, p i * log (p i / q i)) + 1 := by
  let w := fun i => if bad i then exp L else 1
  have hw (i : ι) (_ : i ∈ s) : 0 < w i := by
    unfold w
    split <;> positivity
  have hb' : ∑ i ∈ s, q i * w i ≤ 2 := by
    rw [sum_mul, sum_filter] at hb
    have hstep (i : ι) (hi : i ∈ s) :
        q i * w i ≤ q i + (if bad i then q i * exp L else 0) := by
      have h := hq i hi
      unfold w
      split <;> linarith
    have hx := sum_le_sum hstep
    rw [sum_add_distrib] at hx
    linarith
  refine le_trans (le_of_eq ?_) (entropy_test s p q w hp hq hw hs hb')
  rw [sum_mul, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : bad i <;> simp [w, h]

/-- A small family of short steps can be avoided simultaneously. -/
theorem survives (a b c : ℝ) (ha : a ≤ 1 / 4) (hb : b ≤ 16 * c)
    (hc : c ≤ 1 / 100) : a + b < 1 := by linarith

/-- One path's endpoint contribution for a cycle joining two tuples of size t. -/
theorem endpoint (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hat : a ≤ t) (hbt : b ≤ t) :
    t * (a + b) - 2 * a * b ≤ t * min (a + b) (2 * t - a - b) := by
  rcases le_total (a + b) (2 * t - a - b) with h | h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith [mul_nonneg (sub_nonneg.mpr hat) (sub_nonneg.mpr hbt)]

/-- The minimum signed cut after subtracting the core weights, for three or more labels. -/
theorem cut_bound (t h : ℝ) (ht : 2 ≤ t) (hh : 3 ≤ h) (hh' : h ≤ 4 * t) :
    2 * t * (4 * (8 * t - 1) + 4) ≤ h * (8 * t - h) * (4 * t - 1) := by
  have hp : 0 ≤ (h - 3) * (8 * t - h - 3) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg hp (show 0 ≤ 4 * t - 1 by linarith),
    mul_nonneg (show 0 ≤ t - 2 by linarith) (show 0 ≤ 32 * t + 4 by linarith)]

/-- Two selected core labels use the unrelaxed path bound. -/
theorem two_core (t : ℝ) :
    8 * (8 * t - 1) - 4 * (8 * t - 2) = 4 * (8 * t - 1) + 4 := by ring

/-- A falling-factorial estimate for counting distinct common neighbors. -/
theorem common (s : Finset ι) (d : ι → ℝ) :
    (∑ i ∈ s, d i) ^ 2 ≤
      s.card * ((∑ i ∈ s, d i * (d i - 1)) + ∑ i ∈ s, d i) := by
  rw [← sum_add_distrib]
  simp_rw [show ∀ i, d i * (d i - 1) + d i = d i ^ 2 from fun i => by ring]
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) d

#print axioms slow_scale
#print axioms entropy_test
#print axioms event_cost
#print axioms survives
#print axioms endpoint
#print axioms cut_bound
#print axioms two_core
#print axioms common

end ProximityGap.PaleyWalkWitness
