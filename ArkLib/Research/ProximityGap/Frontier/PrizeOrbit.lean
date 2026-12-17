/-
Copyright (c) 2026 Proximity Prize Contributors. All rights reserved.
Released under the MIT and Apache 2.0 licenses as described in LICENSE-MIT and LICENSE.
Authors: Proximity Prize Contributors
-/
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Simultaneous rotation averaging for weighted punctures

A profile can record which translates of a puncture detect a given agreement
support. Different profiles may use different puncture lengths and thresholds.
One common rotation has weighted detection at most the uniform average. No
coding-theoretic or progression theorem is assumed by these statements.
-/

namespace ProximityGap.PrizeOrbit

open Finset

variable {G C : Type*} [Fintype G] [AddGroup G] [Fintype C]

/-- Total detection for a common rotation of all profiles. -/
noncomputable def detection (w f : C → G → ℝ) (a : G) : ℝ :=
  ∑ c, ∑ x, w c x * f c (x + a)

/-- Averaging a whole collection of weighted profiles keeps one common shift. -/
theorem sum_detection (w f : C → G → ℝ) :
    (∑ a, detection w f a) = ∑ c, (∑ x, w c x) * (∑ x, f c x) := by
  classical
  unfold detection
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hs (x : G) : (∑ a, f c (x + a)) = ∑ a, f c a := by
    exact Equiv.sum_comp (Equiv.addLeft x) (f c)
  simp_rw [hs]
  rw [sum_mul]

/-- Unequal weights cannot force every rotation above its uniform mean.
This permits signed weights as well as nonnegative puncture weights. -/
theorem exists_rotation_le (w f : C → G → ℝ) :
    ∃ a, (Fintype.card G : ℝ) * detection w f a ≤
      ∑ c, (∑ x, w c x) * (∑ x, f c x) := by
  classical
  by_contra h
  push_neg at h
  have hsum := sum_lt_sum (s := (univ : Finset G))
    (fun a _ => le_of_lt (h a)) ⟨0, mem_univ 0, h 0⟩
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_detection] at hsum
  exact (lt_irrefl _ hsum)

/-- Every uniform lower bound on weighted detection is at most the orbit mean. -/
theorem uniform_lower_bound (w f : C → G → ℝ) (b : ℝ)
    (hb : ∀ a, b ≤ detection w f a) :
    (Fintype.card G : ℝ) * b ≤ ∑ c, (∑ x, w c x) * (∑ x, f c x) := by
  obtain ⟨a, ha⟩ := exists_rotation_le w f
  exact (mul_le_mul_of_nonneg_left (hb a) (Nat.cast_nonneg _)).trans ha

/-- A constant weight on each chart type attains the orbit mean at every shift. -/
theorem constant_detection (v : C → ℝ) (f : C → G → ℝ) (a : G) :
    detection (fun c _ => v c) f a = ∑ c, v c * (∑ x, f c x) := by
  classical
  unfold detection
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.addRight a) (f c)

/-- Double counting converts any positive per-message detection guarantee into
an actual list-size bound. The two sides use the same finite incidence table. -/
theorem incidence_list_bound {M J : Type*} [Fintype M] [Fintype J]
    (hit : M → J → ℝ) (w : J → ℝ) (h L : ℝ)
    (hw : ∀ j, 0 ≤ w j)
    (hrow : ∀ m, h ≤ ∑ j, w j * hit m j)
    (hcol : ∀ j, ∑ m, hit m j ≤ L) :
    (Fintype.card M : ℝ) * h ≤ (∑ j, w j) * L := by
  classical
  calc
    (Fintype.card M : ℝ) * h = ∑ _ : M, h := by simp
    _ ≤ ∑ m, ∑ j, w j * hit m j := sum_le_sum fun m _ => hrow m
    _ = ∑ j, w j * ∑ m, hit m j := by rw [sum_comm]; simp_rw [mul_sum]
    _ ≤ ∑ j, w j * L := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (hw j)
    _ = (∑ j, w j) * L := by rw [sum_mul]

#print axioms sum_detection
#print axioms exists_rotation_le
#print axioms uniform_lower_bound
#print axioms constant_detection
#print axioms incidence_list_bound

end ProximityGap.PrizeOrbit
